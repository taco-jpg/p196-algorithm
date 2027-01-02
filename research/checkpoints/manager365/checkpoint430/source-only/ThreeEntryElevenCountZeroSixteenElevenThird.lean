import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroSixteenTwoExcluded

/-!
SOURCE_ONLY_UNCOMPILED.
Actual head16/second11 through flat8/5 and flat4/2 yields a third bound.
This is a necessary same-history restriction. Full count0 and P196 OPEN.
-/
namespace Direct196Nongrowth.ThreeEntryElevenCountZeroSixteenElevenThird

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ThreeEntryElevenCountZeroNinePredecessor
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Direct196Nongrowth.ThreeEntryElevenCountZeroSixteenTwoExcluded
open Direct196Overflow.ForwardPrefix

set_option autoImplicit false
set_option Elab.async false

private theorem small_even_predecessor
    (s K n b : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=2*n)
    (second : columnSum v K 1=b)
    (modes : n=1 ∨ n=2 ∨ n=4 ∨ n=8) (small : b<2*n-1) :
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧ columnSum w K 0=n ∧
      carry (columnSum w K) 1=0 ∧ carry (columnSum w K) (K-1)=0 ∧
      carry (columnSum w K) 2=0 ∧
      b=2*columnSum w K 1+carry (columnSum w K) (K-2) := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,sameWidth,_digits⟩ |
    ⟨growing,grownWidth,digits⟩
  · subst J
    let q := columnSum w K
    have admissible : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have lowZero : carry q 0=0 := rfl
    have headCell := folded_carry_transition q K 0 (by omega)
      admissible.2.2.2.1
    have headOrdinary := headCell.1
    change carry q 1=q 0/10 at headOrdinary
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K-1) (by omega)
    have headMap : nextColumns q K 0=2*n :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega)
      admissible.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap,flat,lowZero] at headEmission
    have headHalf : q 0=n := by omega
    have lowOne : carry q 1=0 := by omega
    have highOne : carry q (K-1)=0 := by omega
    have secondCell := folded_carry_transition q K 1 (by omega)
      admissible.2.2.2.1
    have secondOrdinary := secondCell.1
    have secondReflected := secondCell.2
    rw [show K-1-1=K-2 by omega,highOne] at secondReflected
    have lowTwo : carry q 2=0 := by
      rw [lowOne] at secondOrdinary
      omega
    have secondMap : nextColumns q K 1=b :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := next_column_no_overflow q K 1 (by omega)
      admissible.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,highOne,lowOne,lowTwo]
      at secondEmission
    exact ⟨w,before,edge,flat,headHalf,lowOne,highOne,lowTwo,by omega⟩
  · subst K
    let q := columnSum w J
    have admissible : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0<J := before.1
    have firstRoom : 1<J := by omega
    have lastRoom : J-1<J := by omega
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have unitsOutput : output q 0=v 0 := by
      simpa only [extended,positive,if_true] using units
    change (q 0+0)%10=v 0 at unitsOutput
    have targetHead : v 0+v J=2*n := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have headBound := admissible.2.2.1 0 positive
    have farBit := edge.carry_bounds (J-1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive
      admissible.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have smallHead : q 0=9+2*n ∧ 1≤n ∧ n≤4 := by
      rcases modes with one | two | four | eight <;> omega
    have symmetry : q (J-1)=q 0 := by
      simpa only [show J-1-(J-1)=0 by omega] using
        admissible.2.2.2.1 (J-1) lastRoom
    have secondMap : nextColumns q J 1=b :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 firstRoom growing
    simp only [extended,if_pos lastRoom,output] at secondEmission
    rw [secondMap,symmetry,smallHead.1] at secondEmission
    omega

private theorem flat_zero_one_caps
    (q bit out : Nat) (qBound : q≤18) (bitBound : bit≤1)
    (reflected : (q+bit)/10=1)
    (emitted : out=q%10+(q+bit)%10) :
    out≤17 ∧ (q≤17 → out≤15) := by
  omega

def SixteenElevenFlatChainAt (s K : Nat) (v : Nat → Nat) : Prop :=
  columnSum v K 2≤15 ∧
  ∃ a b : Nat → Nat,
    Canonical (orbit 196 (s-1)) a K ∧
    Canonical (orbit 196 (s-2)) b K ∧
    SameIncomingDigits a v K K ∧ SameIncomingDigits b a K K ∧
    carry (columnSum a K) K=0 ∧ carry (columnSum b K) K=0 ∧
    columnSum a K 0=8 ∧ columnSum a K 1=5 ∧
    columnSum b K 0=4 ∧ columnSum b K 1=2 ∧
    carry (columnSum a K) 2=0 ∧ carry (columnSum a K) (K-2)=1 ∧
    carry (columnSum b K) 2=0 ∧ carry (columnSum b K) (K-2)=1 ∧
    columnSum a K 2≤17

theorem actual_sixteen_eleven_flat_chain
    (s K : Nat) (v : Nat → Nat) (time : 2≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=16)
    (second : columnSum v K 1=11) :
    SixteenElevenFlatChainAt s K v := by
  obtain ⟨a,aBefore,aEdge,aFlat,aHead,_aLowOne,_aFarOne,aLowTwo,aEquation⟩ :=
    small_even_predecessor s K 8 11 v (by omega) canonical room head second
      (Or.inr (Or.inr (Or.inr rfl))) (by decide)
  have aFarBound := aEdge.carry_bounds (K-2) (by omega)
  have aSecond : columnSum a K 1=5 := by omega
  have aFarTwo : carry (columnSum a K) (K-2)=1 := by omega
  obtain ⟨b,bBeforeOld,bEdge,bFlat,bHead,_bLowOne,_bFarOne,bLowTwo,bEquation⟩ :=
    small_even_predecessor (s-1) K 4 5 a (by omega) aBefore room aHead aSecond
      (Or.inr (Or.inr (Or.inl rfl))) (by decide)
  have bBefore : Canonical (orbit 196 (s-2)) b K := by
    simpa only [show s-1-1=s-2 by omega] using bBeforeOld
  have bFarBound := bEdge.carry_bounds (K-2) (by omega)
  have bSecond : columnSum b K 1=2 := by omega
  have bFarTwo : carry (columnSum b K) (K-2)=1 := by omega
  have thirdRoom : 2<K := by omega
  have index : K-1-2=K-3 := by omega
  have bAdmissible := NormalizationBridge.canonical_admissible _ _ _ bBefore
  have bReflected := (folded_carry_transition (columnSum b K) K 2 thirdRoom
    bAdmissible.2.2.2.1).2
  rw [index,bFarTwo] at bReflected
  have bEmission := folded_emission_no_overflow (columnSum b K) K 2
    thirdRoom bAdmissible.2.2.2.1 bFlat
  rw [index,bEdge.columns 2 thirdRoom,bLowTwo] at bEmission
  simp only [Nat.add_zero] at bEmission
  have aThird := (flat_zero_one_caps (columnSum b K 2)
    (carry (columnSum b K) (K-3)) (columnSum a K 2)
    (bAdmissible.2.2.1 2 thirdRoom)
    (bEdge.carry_bounds (K-3) (by omega)) bReflected.symm bEmission).1
  have aAdmissible := NormalizationBridge.canonical_admissible _ _ _ aBefore
  have aReflected := (folded_carry_transition (columnSum a K) K 2 thirdRoom
    aAdmissible.2.2.2.1).2
  rw [index,aFarTwo] at aReflected
  have aEmission := folded_emission_no_overflow (columnSum a K) K 2
    thirdRoom aAdmissible.2.2.2.1 aFlat
  rw [index,aEdge.columns 2 thirdRoom,aLowTwo] at aEmission
  simp only [Nat.add_zero] at aEmission
  have vThird := (flat_zero_one_caps (columnSum a K 2)
    (carry (columnSum a K) (K-3)) (columnSum v K 2)
    (aAdmissible.2.2.1 2 thirdRoom)
    (aEdge.carry_bounds (K-3) (by omega)) aReflected.symm aEmission).2 aThird
  exact ⟨vThird,a,b,aBefore,bBefore,aEdge,bEdge,aFlat,bFlat,
    aHead,aSecond,bHead,bSecond,aLowTwo,aFarTwo,bLowTwo,bFarTwo,aThird⟩

theorem growing_sixteen_eleven_image_third
    (n J K : Nat) (u w : Nat → Nat)
    (canonical : Canonical (orbit 196 n) u J) (room : 3≤J)
    (edge : SameIncomingDigits u w J K)
    (growing : carry (columnSum u J) J=1)
    (head : columnSum u J 0=16) (second : columnSum u J 1=11)
    (third : columnSum u J 2≤15) :
    1≤columnSum w K 2 ∧ columnSum w K 2≤10 := by
  let q := columnSum u J
  have admissible := NormalizationBridge.canonical_admissible _ _ _ canonical
  have lowOne : carry q 1=1 := by
    change (columnSum u J 0+0)/10=1
    rw [head]
    decide
  have lowTwoEquation := (folded_carry_transition q J 1 (by omega)
    admissible.2.2.2.1).1
  have lowTwo : carry q 2=1 := by
    rw [second,lowOne] at lowTwoEquation
    omega
  have thirdRoom : 2<J := by omega
  have reflected := (folded_carry_transition q J 2 thirdRoom
    admissible.2.2.2.1).2
  rw [show J-1-2=J-3 by omega] at reflected
  have farBit := edge.carry_bounds (J-2) (by omega)
  have nextFarBit := edge.carry_bounds (J-3) (by omega)
  have delay := folded_delay_update q J 1 (by omega) admissible.2.2.2.1
  rw [show J-(1+1)=J-2 by omega,show J-1-1=J-2 by omega,second] at delay
  have targetWidth : K=J+1 := by
    rcases edge.digits with flat | grown
    · have endZero := flat.1
      omega
    · exact grown.2.1
  have targetRoom : 2<K := by omega
  have emitted := folded_emission_overflow q J 2 thirdRoom growing
  rw [edge.columns 2 targetRoom,lowTwo,delay] at emitted
  have bound : q 2≤15 := third
  omega

def ActualSevenNineGrowthRefinedAt (s : Nat) (w : Nat → Nat) : Prop :=
  ∃ (u : Nat → Nat) (J : Nat),
    Canonical (orbit 196 (s-2)) u J ∧
    SameIncomingDigits u w J (ActualWidth s) ∧
    SevenImageModes J (ActualWidth s) u w ∧
    SevenNinePreviousProfiles J (ActualWidth s) u ∧
    (carry (columnSum u J) J=0 → columnSum u J 1=9) ∧
    (carry (columnSum u J) J=1 → columnSum u J 1=11) ∧
    (carry (columnSum u J) J=1 →
      SixteenElevenFlatChainAt (s-2) J u ∧
      1≤columnSum w (ActualWidth s) 2 ∧
      columnSum w (ActualWidth s) 2≤10) ∧
    (columnSum w (ActualWidth s) 2=0 → carry (columnSum u J) J=0)

theorem same_actual_seven_nine_growth_refined
    (s : Nat) (w : Nat → Nat) (late : 102≤s)
    (held : ActualSevenNineReducedEarlierAt s w) :
    ActualSevenNineReducedEarlierAt s w ∧
      ActualSevenNineGrowthRefinedAt s w := by
  have original := held
  obtain ⟨u,J,before,edge,modes,profiles,flatNine,growingEleven⟩ := held
  have room := (late_prefix_mem (s-2) J u before (show 100≤s-2 by omega)).1
  have refinement : carry (columnSum u J) J=1 →
      SixteenElevenFlatChainAt (s-2) J u ∧
      1≤columnSum w (ActualWidth s) 2 ∧
      columnSum w (ActualWidth s) 2≤10 := by
    intro endOne
    have headSixteen : columnSum u J 0=16 := by
      rcases profiles with flat | growingProfile
      · have endZero := flat.2.1
        omega
      · exact growingProfile.2.2.1
    have secondEleven := growingEleven endOne
    have chain := actual_sixteen_eleven_flat_chain (s-2) J u (by omega)
      before room headSixteen secondEleven
    have bounds := growing_sixteen_eleven_image_third (s-2) J (ActualWidth s)
      u w before room edge endOne headSixteen secondEleven chain.1
    exact ⟨chain,bounds⟩
  have zeroForcesFlat : columnSum w (ActualWidth s) 2=0 →
      carry (columnSum u J) J=0 := by
    intro zero
    have endBound := edge.carry_bounds J (by omega)
    by_contra nonzero
    have endOne : carry (columnSum u J) J=1 := by omega
    have positive := (refinement endOne).2.1
    omega
  exact ⟨original,u,J,before,edge,modes,profiles,flatNine,growingEleven,
    refinement,zeroForcesFlat⟩

def FourteenEighteenGrowthRefinedAt (s : Nat) : Prop :=
  ∃ w z : Nat → Nat,
    Canonical (orbit 196 (s-1)) w (ActualWidth s) ∧
    Canonical (orbit 196 s) z (ActualWidth s) ∧
    (∀ j,j<ActualWidth s →
      columnSum z (ActualWidth s) j=ActualColumns s j) ∧
    SameIncomingDigits w z (ActualWidth s) (ActualWidth s) ∧
    carry (columnSum w (ActualWidth s)) (ActualWidth s)=0 ∧
    columnSum w (ActualWidth s) 0=7 ∧
    carry (columnSum w (ActualWidth s)) (ActualWidth s-1)=0 ∧
    z 0=7 ∧ z (ActualWidth s-1)=7 ∧
    columnSum w (ActualWidth s) 1=9 ∧
    carry (columnSum w (ActualWidth s)) 1=0 ∧
    carry (columnSum w (ActualWidth s)) 2=0 ∧
    carry (columnSum w (ActualWidth s)) (ActualWidth s-2)=0 ∧
    SevenEarlierAt s w ∧ ActualSevenNineEarlierAt s w ∧
    ActualSevenNineReducedEarlierAt s w ∧
    ActualSevenNineGrowthRefinedAt s w

theorem same_supplied_fourteen_eighteen_growth_refined
    (s : Nat) (late : 102≤s) (held : FourteenEighteenReducedAt s) :
    FourteenEighteenReducedAt s ∧ FourteenEighteenGrowthRefinedAt s := by
  have original := held
  obtain ⟨w,z,before,after,mapped,edge,flat,head,far,units,leading,
    nine,lowOne,lowTwo,farTwo,earlier,sharp,reduced⟩ := held
  have refined := same_actual_seven_nine_growth_refined s w late reduced
  exact ⟨original,w,z,before,after,mapped,edge,flat,head,far,units,leading,
    nine,lowOne,lowTwo,farTwo,earlier,sharp,refined.1,refined.2⟩

theorem same_supplied_count_zero_fourteen_eighteen_growth_refined
    (t L W : Nat) (d e g : Nat → Nat)
    (time : 110≤t) (held : CountOneTenFreshLowData t L W d e g) :
    ((CountOneTenFreshLowData t L W d e g ∧
      ∀ r count : Nat,t-3=r+3*count → count=0 →
        ∀ s : Nat,r=s+2 → ActualHead s=14 → ActualColumns s 1=18 →
          FourteenCanonicalImageAt s ∧ FourteenEighteenEarlierAt s ∧
            FourteenEighteenSharpAt s) ∧
    ∀ r count : Nat,t-3=r+3*count → count=0 →
      ∀ s : Nat,r=s+2 → ActualHead s=14 → ActualColumns s 1=18 →
        FourteenCanonicalImageAt s ∧ FourteenEighteenEarlierAt s ∧
          FourteenEighteenSharpAt s ∧ FourteenEighteenReducedAt s) ∧
    ∀ r count : Nat,t-3=r+3*count → count=0 →
      ∀ s : Nat,r=s+2 → ActualHead s=14 → ActualColumns s 1=18 →
        FourteenEighteenGrowthRefinedAt s := by
  have original := same_supplied_count_zero_fourteen_eighteen_reduced
    t L W d e g time held
  refine ⟨original,?_⟩
  intro r count clock zeroCount s entryClock head second
  have prior := original.2 r count clock zeroCount s entryClock head second
  have refined := same_supplied_fourteen_eighteen_growth_refined s (by omega)
    prior.2.2.2
  exact refined.2

#print axioms SixteenElevenFlatChainAt
#print axioms actual_sixteen_eleven_flat_chain
#print axioms growing_sixteen_eleven_image_third
#print axioms ActualSevenNineGrowthRefinedAt
#print axioms same_actual_seven_nine_growth_refined

#print axioms FourteenEighteenGrowthRefinedAt
#print axioms same_supplied_fourteen_eighteen_growth_refined
#print axioms same_supplied_count_zero_fourteen_eighteen_growth_refined

end Direct196Nongrowth.ThreeEntryElevenCountZeroSixteenElevenThird
