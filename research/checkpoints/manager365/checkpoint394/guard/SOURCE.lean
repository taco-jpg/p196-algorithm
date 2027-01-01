import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent

/-!
SOURCE_ONLY_UNCOMPILED.
The original DoubleLowGuard at B3 excludes Q-prefix 11,9,9,9
followed by a value at most 2. The next row's admissibility is explicit
and is supplied by the SAME original k3 profile in the actual adapter.
The private growing_row is copied literally from c4047029; no new
mathematical credit is assigned to that supplier.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFourGuard

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem growing_row (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  have emission := folded_emission_overflow S K i room growing
  have delay := folded_delay_update S K (i-1) (by omega) admissible.2.2.2.1
  have previous : i-1+1=i := by omega
  have inner : K-1-(i-1)=K-i := by omega
  rw [previous,inner] at delay
  rw [mapped i (by omega),delay] at emission
  exact emission

/-- Original reflected carries and the guard at B3 exclude this prefix.
No artificial transition relation or unproved center condition is used. -/
theorem nine_triple_small_next_impossible
    (W L : Nat) (Q B : Nat → Nat)
    (qAd : Admissible W Q) (bAd : Admissible L B)
    (nextAd : Admissible L (nextColumns B L))
    (width : W+1=L) (room : 4<W)
    (qGrowing : carry Q W=1) (bFlat : carry B L=0)
    (mapped : ∀ j,j<L → nextColumns Q W j=B j)
    (qHead : Q 0=11) (qOne : Q 1=9) (qTwo : Q 2=9)
    (qThree : Q 3=9) (small : Q 4≤2)
    (guard : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3))) :
    False := by
  have qOrdOne : carry Q 1=1 := by
    change (Q 0+0)/10=1
    omega
  have qOrdTwo : carry Q 2=1 := by
    change (Q 1+carry Q 1)/10=1
    omega
  have qOrdThree : carry Q 3=1 := by
    change (Q 2+carry Q 2)/10=1
    omega
  have qOrdFour : carry Q 4=1 := by
    change (Q 3+carry Q 3)/10=1
    omega
  have qIndexFour : W-1-4=W-5 := by omega
  have qIndexThree : W-1-3=W-4 := by omega
  have qIndexTwo : W-1-2=W-3 := by omega
  have qIndexOne : W-1-1=W-2 := by omega
  have qInner := carry_bounded Q W qAd.2.2.1 (W-5) (by omega)
  have qStepFour := (folded_carry_transition Q W 4 (by omega) qAd.2.2.2.1).2
  rw [qIndexFour] at qStepFour
  have qRefFour : carry Q (W-4)=0 := by omega
  have qStepThree := (folded_carry_transition Q W 3 (by omega) qAd.2.2.2.1).2
  rw [qIndexThree] at qStepThree
  have qRefThree : carry Q (W-3)=0 := by omega
  have qStepTwo := (folded_carry_transition Q W 2 (by omega) qAd.2.2.2.1).2
  rw [qIndexTwo] at qStepTwo
  have qRefTwo : carry Q (W-2)=0 := by omega
  have qStepOne := (folded_carry_transition Q W 1 (by omega) qAd.2.2.2.1).2
  rw [qIndexOne] at qStepOne
  have qRefOne : carry Q (W-1)=0 := by omega
  have bZero : B 0=2 := by
    have emission := folded_emission_overflow Q W 0 (by omega) qGrowing
    rw [mapped 0 (by omega)] at emission
    simp only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false] at emission
    change B 0=(Q 0+0)%10+carry Q W at emission
    omega
  have bRowOne := growing_row W L Q B qAd width qGrowing mapped 1 (by omega) (by omega)
  have bOne : B 1=1 := by
    change B 1=(Q 1+carry Q 1)%10+(Q 0+carry Q (W-1))%10 at bRowOne
    omega
  have bRowTwo := growing_row W L Q B qAd width qGrowing mapped 2 (by omega) (by omega)
  have bTwo : B 2=9 := by
    change B 2=(Q 2+carry Q 2)%10+(Q 1+carry Q (W-2))%10 at bRowTwo
    omega
  have bRowThree := growing_row W L Q B qAd width qGrowing mapped 3 (by omega) (by omega)
  have bThree : B 3=9 := by
    change B 3=(Q 3+carry Q 3)%10+(Q 2+carry Q (W-3))%10 at bRowThree
    omega
  have bRowFour := growing_row W L Q B qAd width qGrowing mapped 4 (by omega) (by omega)
  have bFour : B 4=10+Q 4 := by
    change B 4=(Q 4+carry Q 4)%10+(Q 3+carry Q (W-4))%10 at bRowFour
    omega
  have bOrdOne : carry B 1=0 := by
    change (B 0+0)/10=0
    omega
  have bOrdTwo : carry B 2=0 := by
    change (B 1+carry B 1)/10=0
    omega
  have bOrdThree : carry B 3=0 := by
    change (B 2+carry B 2)/10=0
    omega
  have bOrdFour : carry B 4=0 := by
    change (B 3+carry B 3)/10=0
    omega
  have bIndexFour : L-1-4=L-5 := by omega
  have bIndexThree : L-1-3=L-4 := by omega
  have bIndexTwo : L-1-2=L-3 := by omega
  have bIndexOne : L-1-1=L-2 := by omega
  have bInner := carry_bounded B L bAd.2.2.1 (L-5) (by omega)
  have bStepFour := (folded_carry_transition B L 4 (by omega) bAd.2.2.2.1).2
  rw [bIndexFour] at bStepFour
  have bRefFour : carry B (L-4)=1 := by omega
  have bStepThree := (folded_carry_transition B L 3 (by omega) bAd.2.2.2.1).2
  rw [bIndexThree] at bStepThree
  have bRefThree : carry B (L-3)=1 := by omega
  have bStepTwo := (folded_carry_transition B L 2 (by omega) bAd.2.2.2.1).2
  rw [bIndexTwo] at bStepTwo
  have bRefTwo : carry B (L-2)=1 := by omega
  have bStepOne := (folded_carry_transition B L 1 (by omega) bAd.2.2.2.1).2
  rw [bIndexOne] at bStepOne
  have bRefOne : carry B (L-1)=0 := by omega
  let C : Nat → Nat := nextColumns B L
  have cAd : Admissible L C := nextAd
  have cZero : C 0=4 := by
    have emission := folded_emission_no_overflow B L 0 (by omega) bAd.2.2.2.1 bFlat
    change C 0=(B 0+0)%10+(B 0+carry B (L-1))%10 at emission
    omega
  have cOne : C 1=3 := by
    have emission := folded_emission_no_overflow B L 1 (by omega) bAd.2.2.2.1 bFlat
    rw [bIndexOne] at emission
    change C 1=(B 1+carry B 1)%10+(B 1+carry B (L-2))%10 at emission
    omega
  have cTwo : C 2=9 := by
    have emission := folded_emission_no_overflow B L 2 (by omega) bAd.2.2.2.1 bFlat
    rw [bIndexTwo] at emission
    change C 2=(B 2+carry B 2)%10+(B 2+carry B (L-3))%10 at emission
    omega
  have cFour : C 4≤5 := by
    have emission := folded_emission_no_overflow B L 4 (by omega) bAd.2.2.2.1 bFlat
    rw [bIndexFour] at emission
    change C 4=(B 4+carry B 4)%10+(B 4+carry B (L-5))%10 at emission
    omega
  have cOrdOne : carry C 1=0 := by
    change (C 0+0)/10=0
    omega
  have cOrdTwo : carry C 2=0 := by
    change (C 1+carry C 1)/10=0
    omega
  have cOrdThree : carry C 3=0 := by
    change (C 2+carry C 2)/10=0
    omega
  have cInner := carry_bounded C L cAd.2.2.1 (L-5) (by omega)
  have cStepFour := (folded_carry_transition C L 4 (by omega) cAd.2.2.2.1).2
  rw [bIndexFour] at cStepFour
  have cRefFour : carry C (L-4)=0 := by omega
  change DoubleLowGuard (B 3)
    (carry B 3+carry B (L-1-3))
    (carry C 3+carry C (L-1-3)) at guard
  rw [bIndexThree] at guard
  unfold DoubleLowGuard at guard
  omega

/-- The exact surviving P4=14 arm of the supplied downstream record. -/
def TenFourSharpAt (W : Nat) (P R Q : Nat → Nat) : Prop :=
  P 4=14 ∧ R 4=9 ∧ Q 4=9 ∧
  carry P (W-5)=1 ∧ carry R (W-5)=1 ∧
  carry R 5=0 ∧ carry Q 5=1 ∧
  ((carry Q (W-4)=0 ∧ carry Q (W-5)=0) ∨
   (carry Q (W-4)=1 ∧ carry Q (W-5)=1))

theorem refine_supplied_ten_four_downstream
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (nextAd : Admissible L (nextColumns B L))
    (event : ReturnInteriorAt K W S P R Q 4)
    (downstream : TenFourDownstreamAt W P R Q) :
    TenFourDownstreamAt W P R Q ∧ TenFourSharpAt W P R Q := by
  refine ⟨downstream,?_⟩
  rcases downstream.2 with fourteen | fifteen
  · exact fourteen
  · obtain ⟨sAd,pAd,rAd,qAd,bAd,kWidth,wWidth,sGrowing,pFlat,rFlat,qGrowing,
      bFlat,sp,mapP,mapR,mapQ,sZero,sOne,pZero,pOne,rZero,rOne,qZero,qOne,
      pOuter,rOuter,guards,nonlow,restrictions⟩ := rows
    obtain ⟨iLower,iRoom,center,even,prefix,sourcePrefix,pIn,pOut,rIn,rOut,
      qIn,pLower,pUpper,rLower,qUpper,pInner,rInner,pEquation,rEquation,
      qNotThree,qNotEight,pFifteen,pSeventeen⟩ := event
    have qTwo := (prefix 2 (by omega) (by omega)).2.2
    have qThree := (prefix 3 (by omega) (by omega)).2.2
    obtain ⟨pValue,rValue,qValue,portSum,rFive,qFive,qRefFour⟩ := fifteen
    have small : Q 4≤2 := by omega
    exact False.elim (nine_triple_small_next_impossible W L Q B qAd bAd
      nextAd wWidth (by omega) qGrowing bFlat mapQ qZero qOne qTwo qThree
      small (guards 3 (by omega)))

/-- Refine the SAME supplied r,s,i event. The original profile supplies
C-admissibility directly; no stronger actual-history premise is added. -/
theorem refine_supplied_ten_four_event
    (t L W r s i : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (held : (EntryHistoryData r ∧ TenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) (columnSum e L) ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) i ∧
      (i=2 ∨ i=4)) ∧
    (i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) (columnSum g W))) :
    ((EntryHistoryData r ∧ TenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) (columnSum e L) ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) i ∧
      (i=2 ∨ i=4)) ∧
    (i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) (columnSum g W))) ∧
    (i=4 → TenFourSharpAt W
      (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) := by
  refine ⟨held,?_⟩
  intro atFour
  have rows := held.1.2.2.1
  have event := held.1.2.2.2.1
  have downstream := (held.2 atFour).2.2
  have nextAd := (same_selected_second_high t L W d e g old).1
  subst i
  exact (refine_supplied_ten_four_downstream
    (ActualWidth r) W L (ActualColumns r) (ActualColumns (r+1))
    (ActualColumns (r+2)) (columnSum g W) (columnSum e L)
    rows nextAd event downstream).2

#print axioms nine_triple_small_next_impossible
#print axioms refine_supplied_ten_four_downstream
#print axioms refine_supplied_ten_four_event

end Direct196Nongrowth.ThreeEntryElevenReturnTenFourGuard
