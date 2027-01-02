import P196.Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard

/-!
SOURCE_ONLY_UNCOMPILED.
A necessary carry relation for the SAME original ReturnRows and ReturnInteriorAt.
The full actual second-column guard, including its real next row, rules out
the two small Q3 outlets. No independent carry or additional selector is assumed.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry

open DecimalDigits FoldedDecimal NormalizationBridge
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem small_third_growth_lower
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (room : 3<W) (qTwo : Q 2=9) (qSmall : Q 3≤5) :
    4≤Q 3 := by
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kw,wl,sGrowing,pFlat,rFlat,qGrowing,bFlat,
    mapS,mapP,mapR,mapQ,sHead,sOne,pHead,pOne,rHead,rOne,qHead,qOne,
    pOuter,rOuter,doubleLowGuard,nonlow,cells⟩ := rows
  have qBits := carry_bounded Q W qAd.2.2.1
  have qZero : carry Q 0=0 := rfl
  have qStepZero := (folded_carry_transition Q W 0 (by omega)
    qAd.2.2.2.1).1
  have qStepOne := (folded_carry_transition Q W 1 (by omega)
    qAd.2.2.2.1).1
  have qStepTwo := (folded_carry_transition Q W 2 (by omega)
    qAd.2.2.2.1).1
  have qLowOne : carry Q 1=1 := by omega
  have qLowTwo : carry Q 2=1 := by omega
  have qLowThree : carry Q 3=1 := by omega
  have qIndexOne : W-1-1=W-2 := by omega
  have qIndexTwo : W-1-2=W-3 := by omega
  have qIndexThree : W-1-3=W-4 := by omega
  have qNextBound := qBits (W-4) (by omega)
  have qReverseThree := (folded_carry_transition Q W 3 room
    qAd.2.2.2.1).2
  rw [qIndexThree] at qReverseThree
  have qHighThree : carry Q (W-3)=0 := by omega
  have qReverseTwo := (folded_carry_transition Q W 2 (by omega)
    qAd.2.2.2.1).2
  rw [qIndexTwo] at qReverseTwo
  have qHighTwo : carry Q (W-2)=0 := by omega
  have qReverseOne := (folded_carry_transition Q W 1 (by omega)
    qAd.2.2.2.1).2
  rw [qIndexOne] at qReverseOne
  have qHighOne : carry Q (W-1)=0 := by omega

  have outer := next_column_overflow_outer Q W qAd.1 qGrowing
  rw [mapQ 0 (by omega)] at outer
  have bHead : B 0=2 := by omega
  have delayOne := folded_delay_update Q W 0 (by omega) qAd.2.2.2.1
  change extended Q W (W-1)=(Q 0+carry Q (W-1))%10 at delayOne
  have delayedOne : extended Q W (W-1)=1 := by omega
  have emitOne := folded_emission_overflow Q W 1 (by omega) qGrowing
  rw [mapQ 1 (by omega)] at emitOne
  have bOne : B 1=1 := by omega
  have delayTwo := folded_delay_update Q W 1 (by omega) qAd.2.2.2.1
  rw [qIndexOne] at delayTwo
  have delayedTwo : extended Q W (W-2)=9 := by omega
  have emitTwo := folded_emission_overflow Q W 2 (by omega) qGrowing
  rw [mapQ 2 (by omega)] at emitTwo
  have bTwo : B 2=9 := by omega
  have delayThree := folded_delay_update Q W 2 (by omega) qAd.2.2.2.1
  rw [qIndexTwo] at delayThree
  have delayedThree : extended Q W (W-3)=9 := by omega
  have emitThree := folded_emission_overflow Q W 3 room qGrowing
  rw [mapQ 3 (by omega)] at emitThree
  have bThird : B 3=10+Q 3 := by omega

  have bZero : carry B 0=0 := rfl
  have bStepZero := (folded_carry_transition B L 0 (by omega)
    bAd.2.2.2.1).1
  have bStepOne := (folded_carry_transition B L 1 (by omega)
    bAd.2.2.2.1).1
  have bStepTwo := (folded_carry_transition B L 2 (by omega)
    bAd.2.2.2.1).1
  have bLowOne : carry B 1=0 := by omega
  have bLowTwo : carry B 2=0 := by omega
  have bLowThree : carry B 3=0 := by omega
  have bGuardIndex : L-1-2=L-3 := by omega
  have atGuard := doubleLowGuard 2 (by omega)
  rw [bGuardIndex] at atGuard
  have nextLower := (nine_second_guard_next_high L B bAd bFlat
    (by omega) bHead bOne bTwo atGuard).2.2
  have bIndexThree : L-1-3=L-4 := by omega
  have nextEmission := folded_emission_no_overflow B L 3 (by omega)
    bAd.2.2.2.1 bFlat
  rw [bIndexThree] at nextEmission
  have bNextBound := carry_bounded B L bAd.2.2.1 (L-4) (by omega)
  have nextThird :
      nextColumns B L 3=2*(Q 3)+carry B (L-4) := by omega
  omega

theorem same_fourteen_third_carry
    (K W L : Nat) (S P R Q B : Nat → Nat) (i : Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q i)
    (pSecond : P 2=14) (pCases : P 3=14 ∨ P 3=15) :
    i=2 ∧ P 3=14+carry P (W-4) ∧
      ((P 3=14 ∧ carry P (W-4)=0 ∧ R 3=9 ∧
          carry R (W-4)=1 ∧ Q 3=9) ∨
       (P 3=15 ∧ carry P (W-4)=1 ∧ R 3=12 ∧
          Q 3=4+carry R (W-4))) := by
  have originalRows := rows
  have iTwo : i=2 := by
    have lower := interior.1
    apply Classical.byContradiction
    intro different
    have later : 2<i := by omega
    have earlier := (interior.2.2.2.2.1 2 (by decide) later).1
    omega
  rw [iTwo] at interior
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kw,wl,sGrowing,pFlat,rFlat,qGrowing,bFlat,
    mapS,mapP,mapR,mapQ,sHead,sOne,pHead,pOne,rHead,rOne,qHead,qOne,
    pOuter,rOuter,doubleLowGuard,nonlow,cells⟩ := rows
  obtain ⟨lower,inside,gap,even,eventPrefix,sourcePrefix,pLoTwo,pHiTwo,
    rLoTwo,rHiTwo,qLoTwo,pLower,pUpper,rLower,qUpper,pInner,rInner,
    rEquation,qEquation,qNotThree,qNotEight,fifteenGuard,seventeenGuard⟩ :=
    interior
  have room : 3<W := by omega
  have eventIndex : W-1-2=W-3 := by omega
  have nextIndex : W-1-3=W-4 := by omega
  rw [eventIndex] at pInner rInner rEquation qEquation
  have rTwo : R 2=9 := by omega
  have pHighThree : carry P (W-3)=1 := by omega
  have rHighThree : carry R (W-3)=1 := by omega
  have qTwo : Q 2=9 := by omega
  have pStepTwo := (folded_carry_transition P W 2 (by omega)
    pAd.2.2.2.1).1
  have rStepTwo := (folded_carry_transition R W 2 (by omega)
    rAd.2.2.2.1).1
  have pLowThree : carry P 3=1 := by omega
  have rLowThree : carry R 3=0 := by omega
  have pNextBound := carry_bounded P W pAd.2.2.1 (W-4) (by omega)
  have rNextBound := carry_bounded R W rAd.2.2.1 (W-4) (by omega)
  have rReverse := (folded_carry_transition R W 3 room
    rAd.2.2.2.1).2
  rw [nextIndex] at rReverse
  have rEmission := folded_emission_no_overflow P W 3 room
    pAd.2.2.2.1 pFlat
  rw [nextIndex,mapP 3 room] at rEmission
  have qEmission := folded_emission_no_overflow R W 3 room
    rAd.2.2.2.1 rFlat
  rw [nextIndex,mapR 3 room] at qEmission
  have rRange : 9≤R 3 ∧ R 3≤12 := by
    rcases pCases with h | h <;> omega
  have qRange : Q 3=9 ∨ Q 3≤5 := by
    by_cases atNine : R 3=9
    · left
      have rNextOne : carry R (W-4)=1 := by omega
      omega
    · right
      have rTen : 10≤R 3 := by omega
      omega
  have qLower : Q 3=9 ∨ 4≤Q 3 := by
    rcases qRange with nine | small
    · exact Or.inl nine
    · exact Or.inr (small_third_growth_lower K W L S P R Q B
        originalRows room qTwo small)
  have pRelation : P 3=14+carry P (W-4) := by
    rcases pCases with h | h <;> rcases qLower with hq | hq <;> omega
  refine ⟨iTwo,pRelation,?_⟩
  rcases pCases with pFourteen | pFifteen
  · left
    have pNextZero : carry P (W-4)=0 := by omega
    have rNine : R 3=9 := by omega
    have rNextOne : carry R (W-4)=1 := by omega
    have qNine : Q 3=9 := by omega
    exact ⟨pFourteen,pNextZero,rNine,rNextOne,qNine⟩
  · right
    have pNextOne : carry P (W-4)=1 := by omega
    have rTwelve : R 3=12 := by omega
    have qEquationThird : Q 3=4+carry R (W-4) := by omega
    exact ⟨pFifteen,pNextOne,rTwelve,qEquationThird⟩


set_option autoImplicit false
set_option Elab.async false

example (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (room : 3<W) (qTwo : Q 2=9) (qSmall : Q 3≤5) : 4≤Q 3 :=
  @small_third_growth_lower K W L S P R Q B rows room qTwo qSmall

#print axioms small_third_growth_lower

example (K W L : Nat) (S P R Q B : Nat → Nat) (i : Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q i)
    (pSecond : P 2=14) (pCases : P 3=14 ∨ P 3=15) : i=2 ∧ P 3=14+carry P (W-4) ∧
      ((P 3=14 ∧ carry P (W-4)=0 ∧ R 3=9 ∧
          carry R (W-4)=1 ∧ Q 3=9) ∨
       (P 3=15 ∧ carry P (W-4)=1 ∧ R 3=12 ∧
          Q 3=4+carry R (W-4))) :=
  @Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry.same_fourteen_third_carry K W L S P R Q B i rows interior pSecond pCases

#print axioms Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry.same_fourteen_third_carry

end Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry

namespace FoldedDecimal
open DecimalDigits
example (L : Nat) (q : Nat → Nat) : Prop :=
  @FoldedDecimal.Admissible L q

example (L : Nat) (q : Nat → Nat) : (@FoldedDecimal.Admissible L q) ↔ (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := by rfl

#print axioms FoldedDecimal.Admissible

end FoldedDecimal

namespace DecimalDigits

example (q : Nat → Nat) : Nat → Nat :=
  @DecimalDigits.carry q

example (q : Nat → Nat) : DecimalDigits.carry q 0=0 := by rfl

example (q : Nat → Nat) (i : Nat) : DecimalDigits.carry q (i+1)=(q i+DecimalDigits.carry q i)/10 := by rfl

#print axioms DecimalDigits.carry

end DecimalDigits

namespace FoldedDecimal
open DecimalDigits
example (q : Nat → Nat) (L : Nat) : Nat :=
  @FoldedDecimal.nextWidth q L

example (q : Nat → Nat) (L : Nat) : (@FoldedDecimal.nextWidth q L) = (if carry q L = 0 then L else L + 1) := by rfl

#print axioms FoldedDecimal.nextWidth

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
example (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=
  @FoldedDecimal.nextColumns q L i

example (q : Nat → Nat) (L : Nat) (i : Nat) : (@FoldedDecimal.nextColumns q L i) = (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := by rfl

#print axioms FoldedDecimal.nextColumns

end FoldedDecimal

namespace DecimalDigits

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1 :=
  @DecimalDigits.carry_bounded q L hq

#print axioms DecimalDigits.carry_bounded

end DecimalDigits

namespace FoldedDecimal
open DecimalDigits
example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  @FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms FoldedDecimal.folded_carry_transition

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) : nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.folded_emission_no_overflow

end FoldedDecimal

namespace NormalizationBridge
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) : Admissible (nextWidth q L) (nextColumns q L) :=
  @NormalizationBridge.admissible_next q L ha

#print axioms NormalizationBridge.admissible_next

end NormalizationBridge

namespace Direct196Nongrowth

example (a s t : Nat) : Prop :=
  @Direct196Nongrowth.DoubleLowGuard a s t

example (a s t : Nat) : (@Direct196Nongrowth.DoubleLowGuard a s t) ↔ (a % 5 = 0 ∨
  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨
  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨
  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))) := by rfl

#print axioms Direct196Nongrowth.DoubleLowGuard

end Direct196Nongrowth

namespace Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard
open DecimalDigits FoldedDecimal NormalizationBridge
example (L : Nat) (B : Nat → Nat)
    (bAd : Admissible L B) (bFlat : carry B L=0)
    (room : 3<L) (headTwo : B 0=2) (oneOne : B 1=1)
    (secondNine : B 2=9)
    (atGuard : DoubleLowGuard (B 2)
      (carry B 2+carry B (L-3))
      (carry (nextColumns B L) 2+carry (nextColumns B L) (L-3))) : carry B (L-3)=1 ∧ carry (nextColumns B L) (L-3)=1 ∧
      9≤nextColumns B L 3 :=
  @Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard.nine_second_guard_next_high L B bAd bFlat room headTwo oneOne secondNine atGuard

#print axioms Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard.nine_second_guard_next_high

end Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard

namespace DecimalDigits
open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196
example (q : Nat → Nat) (L i : Nat) : Nat :=
  @DecimalDigits.extended q L i

example (q : Nat → Nat) (L i : Nat) : (@DecimalDigits.extended q L i) = (if i < L then output q i else carry q L) := by rfl

#print axioms DecimalDigits.extended

end DecimalDigits

namespace FoldedDecimal
open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196
example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hc : carry q L = 1) : nextColumns q L i =
      (q i + carry q i) % 10 + extended q L (L - i) :=
  @FoldedDecimal.folded_emission_overflow q L i hi hc

#print axioms FoldedDecimal.folded_emission_overflow

end FoldedDecimal

namespace FoldedDecimal
open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196
example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : extended q L (L - (i + 1)) =
      (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_delay_update q L i hi hs

#print axioms FoldedDecimal.folded_delay_update

end FoldedDecimal

namespace FoldedDecimal
open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196
example (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc : carry q L = 1) : nextColumns q L 0 + 10 * carry q 1 = q 0 + 1 :=
  @FoldedDecimal.next_column_overflow_outer q L hL hc

#print axioms FoldedDecimal.next_column_overflow_outer

end FoldedDecimal

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
example (K W L : Nat) (S P R Q B : Nat → Nat) : Prop :=
  @Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows K W L S P R Q B

example (K W L : Nat) (S P R Q B : Nat → Nat) : (@Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows K W L S P R Q B) ↔ (Admissible K S ∧ Admissible W P ∧ Admissible W R ∧
  Admissible W Q ∧ Admissible L B ∧ K+1=W ∧ W+1=L ∧
  carry S K=1 ∧ carry P W=0 ∧ carry R W=0 ∧ carry Q W=1 ∧
  carry B L=0 ∧
  (∀ j,j<W → nextColumns S K j=P j) ∧
  (∀ j,j<W → nextColumns P W j=R j) ∧
  (∀ j,j<W → nextColumns R W j=Q j) ∧
  (∀ j,j<L → nextColumns Q W j=B j) ∧
  S 0=11 ∧ S 1=7 ∧ P 0=2 ∧ P 1=9 ∧ R 0=5 ∧ R 1=9 ∧
  Q 0=11 ∧ Q 1=9 ∧ carry P (W-1)=1 ∧ carry R (W-1)=1 ∧
  (∀ j,j<L → DoubleLowGuard (B j)
    (carry B j+carry B (L-1-j))
    (carry (nextColumns B L) j+carry (nextColumns B L) (L-1-j))) ∧
  (∃ j,j<L ∧ 10≤B j) ∧
  (∀ j,0<j → j<W → IncomingPhysicalCell W L Q B j ∧
    IncomingPairRestrictions W Q j)) := by rfl

#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
example (K W : Nat) (S P R Q : Nat → Nat) (i : Nat) : Prop :=
  @Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt K W S P R Q i

example (K W : Nat) (S P R Q : Nat → Nat) (i : Nat) : (@Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt K W S P R Q i) ↔ (2≤i ∧ i<K ∧ 2*i+2<W ∧ i%2=0 ∧
  (∀ j,0<j → j<i → P j=9 ∧ R j=9 ∧ Q j=9) ∧
  (∀ j,0<j → j<i →
    (j%2=1 → S j=7 ∨ S j=16) ∧
    (j%2=0 → S j=2 ∨ S j=11)) ∧
  carry P i=0 ∧ carry P (W-i)=1 ∧
  carry R i=0 ∧ carry R (W-i)=1 ∧ carry Q i=1 ∧
  14≤P i ∧ P i≤17 ∧ 9≤R i ∧ Q i≤11 ∧
  carry P (W-1-i)≤1 ∧ carry R (W-1-i)≤1 ∧
  R i+20=2*P i+carry P (W-1-i) ∧
  Q i+10*(R i/10+1)=2*R i+carry R (W-1-i) ∧
  Q i≠3 ∧ Q i≠8 ∧
  (P i=15 → carry P (W-1-i)+carry R (W-1-i)≤1) ∧
  (P i=17 → 1≤carry P (W-1-i)+carry R (W-1-i) ∧
    S (i-1)=7 ∧ S i=9 ∧ carry S i=0 ∧
    carry S (i+1)=0 ∧ carry S (K-i)=1 ∧ carry S (K-1-i)=1)) := by rfl

#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt

end Direct196Nongrowth.ThreeEntryElevenReturnInterior
