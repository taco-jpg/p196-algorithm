import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroNinePredecessor

/-!
SOURCE_ONLY_UNCOMPILED.
The original outer-one source/module/object route is bound by the additive
e5696e10 custody record; current execution installation remains unverified.
This excludes actual head16/second2 through actual small-even predecessors.
It retains the SAME count0 head14/second18 witnesses and the whole prior
conclusion. Flat[3,9] and growing[16,11] remain. No count0 exhaustiveness
or resolution of P196 is asserted.
-/
namespace Direct196Nongrowth.ThreeEntryElevenCountZeroSixteenTwoExcluded

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ThreeEntryElevenCountZeroNinePredecessor
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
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

theorem actual_two_zero_third_eighteen
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=2)
    (second : columnSum v K 1=0) :
    columnSum v K 2=18 ∧ carry (columnSum v K) (K-2)=1 := by
  obtain ⟨w,before,edge,flat,one,_lowOne,_farOne,lowTwo,equation⟩ :=
    small_even_predecessor s K 1 0 v time canonical room head second
      (Or.inl rfl) (by decide)
  have sourceSecond : columnSum w K 1=0 := by omega
  have farTwo : carry (columnSum w K) (K-2)=0 := by omega
  have outer :=
    P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      (s-1) w K before one
  have thirdLower := outer.2.2.1 sourceSecond
  have admissible := NormalizationBridge.canonical_admissible _ _ _ before
  have thirdCell := folded_carry_transition (columnSum w K) K 2 (by omega)
    admissible.2.2.2.1
  have thirdOrdinary := thirdCell.1
  have thirdReflected := thirdCell.2
  rw [show K-1-2=K-3 by omega,farTwo] at thirdReflected
  have thirdNine : columnSum w K 2=9 := by omega
  have farThree : carry (columnSum w K) (K-3)=0 := by omega
  have lowThree : carry (columnSum w K) 3=0 := by
    rw [thirdNine,lowTwo] at thirdOrdinary
    omega
  have thirdMap : nextColumns (columnSum w K) K 2=columnSum v K 2 :=
    edge.columns 2 (by omega)
  have thirdEmission := next_column_no_overflow (columnSum w K) K 2 (by omega)
    admissible.2.2.2.1 flat
  rw [show K-1-2=K-3 by omega,thirdMap,thirdNine,lowTwo,lowThree,farTwo,farThree]
    at thirdEmission
  have thirdEighteen : columnSum v K 2=18 := by omega
  have targetAdmissible := NormalizationBridge.canonical_admissible _ _ _ canonical
  have targetReflected := (folded_carry_transition (columnSum v K) K 2
    (by omega) targetAdmissible.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,thirdEighteen] at targetReflected
  have targetFar := carry_bounded (columnSum v K) K
    (columnSum_bounded v K canonical.2.1) (K-3) (by omega)
  exact ⟨thirdEighteen,by omega⟩

theorem actual_four_second_ne_zero
    (s K : Nat) (v : Nat → Nat) (time : 2≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=4) :
    columnSum v K 1≠0 := by
  intro second
  obtain ⟨w,before,_edge,_flat,two,_lowOne,_farOne,_lowTwo,equation⟩ :=
    small_even_predecessor s K 2 0 v (by omega) canonical room head second
      (Or.inr (Or.inl rfl)) (by decide)
  have sourceSecond : columnSum w K 1=0 := by omega
  have farTwo : carry (columnSum w K) (K-2)=0 := by omega
  have forced := actual_two_zero_third_eighteen (s-1) K w (by omega)
    before room two sourceSecond
  omega

theorem actual_eight_second_ne_one
    (s K : Nat) (v : Nat → Nat) (time : 3≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=8) :
    columnSum v K 1≠1 := by
  intro second
  obtain ⟨w,before,_edge,_flat,four,_lowOne,_farOne,_lowTwo,equation⟩ :=
    small_even_predecessor s K 4 1 v (by omega) canonical room head second
      (Or.inr (Or.inr (Or.inl rfl))) (by decide)
  have sourceSecond : columnSum w K 1=0 := by omega
  exact actual_four_second_ne_zero (s-1) K w (by omega) before room four sourceSecond

theorem actual_sixteen_second_ne_two
    (s K : Nat) (v : Nat → Nat) (time : 4≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=16) :
    columnSum v K 1≠2 := by
  intro second
  obtain ⟨w,before,edge,_flat,eight,_lowOne,_farOne,_lowTwo,equation⟩ :=
    small_even_predecessor s K 8 2 v (by omega) canonical room head second
      (Or.inr (Or.inr (Or.inr rfl))) (by decide)
  have farBound := edge.carry_bounds (K-2) (by omega)
  have sourceSecond : columnSum w K 1=1 := by omega
  exact actual_eight_second_ne_one (s-1) K w (by omega) before room eight sourceSecond

def ActualSevenNineReducedEarlierAt (s : Nat) (w : Nat → Nat) : Prop :=
  ∃ (u : Nat → Nat) (J : Nat),
    Canonical (orbit 196 (s-2)) u J ∧
    SameIncomingDigits u w J (ActualWidth s) ∧
    SevenImageModes J (ActualWidth s) u w ∧
    SevenNinePreviousProfiles J (ActualWidth s) u ∧
    (carry (columnSum u J) J=0 → columnSum u J 1=9) ∧
    (carry (columnSum u J) J=1 → columnSum u J 1=11)

theorem same_actual_seven_nine_reduced_earlier
    (s : Nat) (w : Nat → Nat) (late : 102≤s)
    (held : ActualSevenNineEarlierAt s w) :
    ActualSevenNineEarlierAt s w ∧ ActualSevenNineReducedEarlierAt s w := by
  have original := held
  obtain ⟨u,J,before,edge,modes,profiles,flatNine⟩ := held
  have room := (late_prefix_mem (s-2) J u before (show 100≤s-2 by omega)).1
  refine ⟨original,u,J,before,edge,modes,profiles,flatNine,?_⟩
  intro endOne
  rcases profiles with flat | growing
  · have endZero := flat.2.1
    omega
  · obtain ⟨_width,_end,headSixteen,_low,cases⟩ := growing
    rcases cases with two | eleven
    · exact (actual_sixteen_second_ne_two (s-2) J u (by omega)
        before room headSixteen two.1).elim
    · exact eleven.1

def FourteenEighteenReducedAt (s : Nat) : Prop :=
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
    ActualSevenNineReducedEarlierAt s w

theorem same_supplied_fourteen_eighteen_reduced
    (s : Nat) (late : 102≤s) (held : FourteenEighteenSharpAt s) :
    FourteenEighteenSharpAt s ∧ FourteenEighteenReducedAt s := by
  have original := held
  obtain ⟨w,z,before,after,mapped,edge,flat,head,far,units,leading,
    nine,lowOne,lowTwo,farTwo,earlier,sharp⟩ := held
  have refined := same_actual_seven_nine_reduced_earlier s w late sharp
  exact ⟨original,w,z,before,after,mapped,edge,flat,head,far,units,leading,
    nine,lowOne,lowTwo,farTwo,earlier,refined.1,refined.2⟩

theorem same_supplied_count_zero_fourteen_eighteen_reduced
    (t L W : Nat) (d e g : Nat → Nat)
    (time : 110≤t) (held : CountOneTenFreshLowData t L W d e g) :
    (CountOneTenFreshLowData t L W d e g ∧
      ∀ r count : Nat,t-3=r+3*count → count=0 →
        ∀ s : Nat,r=s+2 → ActualHead s=14 → ActualColumns s 1=18 →
          FourteenCanonicalImageAt s ∧ FourteenEighteenEarlierAt s ∧
            FourteenEighteenSharpAt s) ∧
    ∀ r count : Nat,t-3=r+3*count → count=0 →
      ∀ s : Nat,r=s+2 → ActualHead s=14 → ActualColumns s 1=18 →
        FourteenCanonicalImageAt s ∧ FourteenEighteenEarlierAt s ∧
          FourteenEighteenSharpAt s ∧ FourteenEighteenReducedAt s := by
  have original := same_supplied_count_zero_fourteen_eighteen_sharp
    t L W d e g time held
  refine ⟨original,?_⟩
  intro r count clock zeroCount s entryClock head second
  have prior := original.2 r count clock zeroCount s entryClock head second
  have reduced := same_supplied_fourteen_eighteen_reduced s (by omega) prior.2.2
  exact ⟨prior.1,prior.2.1,reduced.1,reduced.2⟩

#print axioms small_even_predecessor
#print axioms actual_two_zero_third_eighteen
#print axioms actual_four_second_ne_zero
#print axioms actual_eight_second_ne_one
#print axioms actual_sixteen_second_ne_two
#print axioms ActualSevenNineReducedEarlierAt
#print axioms same_actual_seven_nine_reduced_earlier
#print axioms FourteenEighteenReducedAt
#print axioms same_supplied_fourteen_eighteen_reduced
#print axioms same_supplied_count_zero_fourteen_eighteen_reduced

end Direct196Nongrowth.ThreeEntryElevenCountZeroSixteenTwoExcluded
