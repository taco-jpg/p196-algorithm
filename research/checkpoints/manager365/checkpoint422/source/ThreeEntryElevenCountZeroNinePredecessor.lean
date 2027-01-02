import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
SOURCE_ONLY_UNCOMPILED.
Original6fa source is authenticated; its installed module/provider
mapping remains UNBOUND. This refines the SAME head14/second18 count0
ancestry. Earlier flat[3,14] is excluded; flat[3,9], growing[16,2]
and growing[16,11] remain. No count0 exhaustiveness is asserted.
-/
namespace Direct196Nongrowth.ThreeEntryElevenCountZeroNinePredecessor

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Direct196Overflow.ForwardPrefix

set_option autoImplicit false
set_option Elab.async false

theorem actual_three_second_le_twelve
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=3) :
    columnSum v K 1≤12 := by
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
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K-1) (by omega)
    have headMap : nextColumns q K 0=3 :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega)
      admissible.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap,flat,lowZero] at headEmission
    have headOne : q 0=1 := by omega
    have lowOne : carry q 1=0 := by omega
    have highOne : carry q (K-1)=1 := by omega
    have actualBound :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (s-1) w K before headOne
    have secondBound : q 1≤10 := actualBound.1
    have secondBit := edge.carry_bounds (K-2) (by omega)
    have secondMap : nextColumns q K 1=columnSum v K 1 :=
      edge.columns 1 (by omega)
    have secondEmission := next_column_no_overflow q K 1 (by omega)
      admissible.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,highOne,lowOne] at secondEmission
    omega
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
    have targetHead : v 0+v J=3 := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have headBound := admissible.2.2.1 0 positive
    have farBit := edge.carry_bounds (J-1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive
      admissible.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have headTwelve : q 0=12 := by omega
    have symmetry : q (J-1)=q 0 := by
      simpa only [show J-1-(J-1)=0 by omega] using
        admissible.2.2.2.1 (J-1) lastRoom
    have secondMap : nextColumns q J 1=columnSum v (J+1) 1 :=
      edge.columns 1 (by omega)
    have secondEmission := folded_emission_overflow q J 1 firstRoom growing
    simp only [extended,if_pos lastRoom,output] at secondEmission
    rw [secondMap,symmetry,headTwelve] at secondEmission
    omega

def SevenNinePreviousProfiles (J K : Nat) (u : Nat → Nat) : Prop :=
  (J=K ∧ carry (columnSum u J) J=0 ∧ columnSum u J 0=3 ∧
    carry (columnSum u J) 1=0 ∧ carry (columnSum u J) (J-1)=1 ∧
    carry (columnSum u J) (J-2)=1 ∧
    ((columnSum u J 1=9 ∧ carry (columnSum u J) 2=0) ∨
     (columnSum u J 1=14 ∧ carry (columnSum u J) 2=1))) ∨
  (J+1=K ∧ carry (columnSum u J) J=1 ∧ columnSum u J 0=16 ∧
    carry (columnSum u J) 1=1 ∧
    ((columnSum u J 1=2 ∧ carry (columnSum u J) 2=0 ∧
        carry (columnSum u J) (J-1)=0) ∨
     (columnSum u J 1=11 ∧ carry (columnSum u J) 2=1 ∧
        carry (columnSum u J) (J-1)=1)))

theorem canonical_seven_nine_profiles
    (n J K : Nat) (u w : Nat → Nat)
    (before : Canonical n u J) (room : 3≤K)
    (edge : SameIncomingDigits u w J K)
    (modes : SevenImageModes J K u w)
    (second : columnSum w K 1=9) :
    SevenNinePreviousProfiles J K u := by
  have admissible := NormalizationBridge.canonical_admissible n u J before
  rcases modes with flat | growing
  · obtain ⟨width,endZero,headThree,farOne,_units,_leading⟩ := flat
    subst K
    have lowOne : carry (columnSum u J) 1=0 := by
      change (columnSum u J 0+0)/10=0
      rw [headThree]
    have highOne := farOne
    have firstCell := folded_carry_transition (columnSum u J) J 1 (by omega)
      admissible.2.2.2.1
    have firstOrdinary := firstCell.1
    have firstReflected := firstCell.2
    rw [show J-1-1=J-2 by omega,highOne] at firstReflected
    have firstBit := edge.carry_bounds (J-2) (by omega)
    have firstBound := admissible.2.2.1 1 (by omega)
    have firstMap : nextColumns (columnSum u J) J 1=9 :=
      (edge.columns 1 (by omega)).trans second
    have firstEmission := next_column_no_overflow (columnSum u J) J 1 (by omega)
      admissible.2.2.2.1 endZero
    rw [show J-1-1=J-2 by omega,firstMap,highOne,lowOne] at firstEmission
    have reflectedOne : carry (columnSum u J) (J-2)=1 := by omega
    have cases :
        (columnSum u J 1=9 ∧ carry (columnSum u J) 2=0) ∨
        (columnSum u J 1=14 ∧ carry (columnSum u J) 2=1) := by omega
    exact Or.inl ⟨rfl,endZero,headThree,lowOne,highOne,reflectedOne,cases⟩
  · obtain ⟨width,endOne,headSixteen,_units,_leading⟩ := growing
    have positive : 0<J := before.1
    have firstRoom : 1<J := by omega
    have lastRoom : J-1<J := by omega
    have lowOne : carry (columnSum u J) 1=1 := by
      change (columnSum u J 0+0)/10=1
      rw [headSixteen]
    have firstCell := folded_carry_transition (columnSum u J) J 1 firstRoom
      admissible.2.2.2.1
    have firstOrdinary := firstCell.1
    have firstReflected := firstCell.2
    rw [show J-1-1=J-2 by omega] at firstReflected
    have firstBit := edge.carry_bounds (J-2) (by omega)
    have highBit := edge.carry_bounds (J-1) (by omega)
    have firstBound := admissible.2.2.1 1 firstRoom
    have symmetry : columnSum u J (J-1)=columnSum u J 0 := by
      simpa only [show J-1-(J-1)=0 by omega] using
        admissible.2.2.2.1 (J-1) lastRoom
    have firstMap : nextColumns (columnSum u J) J 1=9 :=
      (edge.columns 1 (by omega)).trans second
    have firstEmission :=
      folded_emission_overflow (columnSum u J) J 1 firstRoom endOne
    simp only [extended,if_pos lastRoom,output] at firstEmission
    rw [firstMap,symmetry,headSixteen,lowOne] at firstEmission
    have cases :
        (columnSum u J 1=2 ∧ carry (columnSum u J) 2=0 ∧
            carry (columnSum u J) (J-1)=0) ∨
        (columnSum u J 1=11 ∧ carry (columnSum u J) 2=1 ∧
            carry (columnSum u J) (J-1)=1) := by omega
    exact Or.inr ⟨width,endOne,headSixteen,lowOne,cases⟩

def ActualSevenNineEarlierAt (s : Nat) (w : Nat → Nat) : Prop :=
  ∃ (u : Nat → Nat) (J : Nat),
    Canonical (orbit 196 (s-2)) u J ∧
    SameIncomingDigits u w J (ActualWidth s) ∧
    SevenImageModes J (ActualWidth s) u w ∧
    SevenNinePreviousProfiles J (ActualWidth s) u ∧
    (carry (columnSum u J) J=0 → columnSum u J 1=9)

theorem same_actual_seven_nine_earlier
    (s : Nat) (w : Nat → Nat) (late : 102≤s)
    (canonical : Canonical (orbit 196 (s-1)) w (ActualWidth s))
    (second : columnSum w (ActualWidth s) 1=9)
    (held : SevenEarlierAt s w) :
    SevenEarlierAt s w ∧ ActualSevenNineEarlierAt s w := by
  have original := held
  obtain ⟨u,J,before,edge,modes⟩ := held
  have room := (late_prefix_mem (s-1) (ActualWidth s) w canonical
    (show 100≤s-1 by omega)).1
  have profiles := canonical_seven_nine_profiles
    (orbit 196 (s-2)) J (ActualWidth s) u w before room edge modes second
  refine ⟨original,u,J,before,edge,modes,profiles,?_⟩
  intro flatMode
  rcases profiles with flat | growing
  · obtain ⟨width,_end,head,_low,_far,_farTwo,cases⟩ := flat
    rcases cases with nine | fourteen
    · exact nine.1
    · have actualBound := actual_three_second_le_twelve (s-2) J u
        (by omega) before (by omega) head
      omega
  · have endOne := growing.2.1
    omega

def FourteenEighteenSharpAt (s : Nat) : Prop :=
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
    SevenEarlierAt s w ∧ ActualSevenNineEarlierAt s w

theorem same_supplied_fourteen_eighteen_sharp
    (s : Nat) (late : 102≤s) (held : FourteenEighteenEarlierAt s) :
    FourteenEighteenEarlierAt s ∧ FourteenEighteenSharpAt s := by
  have original := held
  obtain ⟨w,z,before,after,mapped,edge,flat,head,far,units,leading,
    nine,lowOne,lowTwo,farTwo,earlier⟩ := held
  have refined := same_actual_seven_nine_earlier s w late before nine earlier
  exact ⟨original,w,z,before,after,mapped,edge,flat,head,far,units,leading,
    nine,lowOne,lowTwo,farTwo,refined.1,refined.2⟩

theorem same_supplied_count_zero_fourteen_eighteen_sharp
    (t L W : Nat) (d e g : Nat → Nat)
    (time : 110≤t) (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
    ∀ r count : Nat,t-3=r+3*count → count=0 →
      ∀ s : Nat,r=s+2 → ActualHead s=14 → ActualColumns s 1=18 →
        FourteenCanonicalImageAt s ∧ FourteenEighteenEarlierAt s ∧
          FourteenEighteenSharpAt s := by
  refine ⟨held,?_⟩
  intro r count clock zeroCount s entryClock head second
  have original := (same_supplied_count_zero_fourteen_eighteen_history
    t L W d e g time held).2 r count clock zeroCount s entryClock head second
  have sharp := same_supplied_fourteen_eighteen_sharp s (by omega) original.2
  exact ⟨original.1,sharp.1,sharp.2⟩

#print axioms actual_three_second_le_twelve
#print axioms SevenNinePreviousProfiles
#print axioms canonical_seven_nine_profiles
#print axioms ActualSevenNineEarlierAt
#print axioms same_actual_seven_nine_earlier
#print axioms FourteenEighteenSharpAt
#print axioms same_supplied_fourteen_eighteen_sharp
#print axioms same_supplied_count_zero_fourteen_eighteen_sharp

end Direct196Nongrowth.ThreeEntryElevenCountZeroNinePredecessor
