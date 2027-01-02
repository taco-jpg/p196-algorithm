import P196.Direct196Nongrowth.TwoEntry1191ZeroEarlier
import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry

/-!
SOURCE_ONLY_UNCOMPILED.
This consumes only the generic canonical_fourteen_image theorem from the
second import, not its count-zero caller. The supplied t-4 row and all of
its growing ports remain fixed. The actual t-5 image has head7 and a
correlated second2/reflected0 or second6/reflected1; both ordinary second
outlets are0. Neither branch is excluded, and no further local ancestry
catalogue, forced palindrome, or unrestricted G_K2 claim is made.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroGrowingImage

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open SevenColumnProjection Agent124.Forward

set_option autoImplicit false
set_option Elab.async false

/-- The earlier digits and both relevant carries belong to the actual
canonical image of the supplied v. The bit on the right is a carry of v. -/
def SevenImageOfGrowingZeroAt (t K : Nat) (v : Nat → Nat) : Prop :=
  ∃ u : Nat → Nat,
    Canonical (orbit 196 (t-5)) u K ∧
    SameIncomingDigits u v K K ∧
    carry (columnSum u K) K=0 ∧ columnSum u K 0=7 ∧
    carry (columnSum u K) 1=0 ∧ carry (columnSum u K) 2=0 ∧
    carry (columnSum u K) (K-1)=0 ∧
    v 0=7 ∧ v (K-1)=7 ∧
    columnSum u K 1=2+4*carry (columnSum v K) (K-1) ∧
    carry (columnSum u K) (K-2)=carry (columnSum v K) (K-1)

/-- Direct reuse of the existing generic image theorem, followed by one
actual paired second cell. No count0 or count1 premise is imported. -/
theorem same_growing_zero_seven_image
    (t K : Nat) (v : Nat → Nat) (time : 110≤t)
    (canonical : Canonical (orbit 196 (t-4)) v K)
    (room : 5≤K)
    (ports : GrowingFiveNineTenNineAt (columnSum v K) K) :
    GrowingFiveNineTenNineAt (columnSum v K) K ∧
    SevenImageOfGrowingZeroAt t K v := by
  have original := ports
  obtain ⟨head,_first,sigmaBit,_tauBit,_upsilonBit,
    second,_secondOutlet,_third,_thirdOutlet,_fourth,_fourthOutlet⟩ := ports
  obtain ⟨u,J,before⟩ := canonical_exists (orbit 196 (t-5))
    (orbit_positive 196 (by decide) (t-5))
  have stepEquation : step (orbit 196 (t-5))=orbit 196 (t-4) := by
    calc
      step (orbit 196 (t-5))=orbit 196 (t-5+1) := rfl
      _=orbit 196 (t-4) := by rw [show t-5+1=t-4 by omega]
  obtain ⟨edge,sameWidth,flat,headSeven,farZero,units,leading⟩ :=
    canonical_fourteen_image
      (orbit 196 (t-5)) (orbit 196 (t-4)) J K u v
      before canonical stepEquation head
  subst J
  have admissible := NormalizationBridge.canonical_admissible
    (orbit 196 (t-5)) u K before
  have lowOne : carry (columnSum u K) 1=0 := by
    change (columnSum u K 0+0)/10=0
    rw [headSeven]
  have secondRow :=
    (folded_emission_no_overflow (columnSum u K) K 1 (by omega)
      admissible.2.2.2.1 flat).symm.trans (edge.columns 1 (by omega))
  rw [show K-1-1=K-2 by omega,lowOne,Nat.add_zero,second] at secondRow
  have secondHigh := (folded_carry_transition (columnSum u K) K 1
    (by omega) admissible.2.2.2.1).2
  rw [show K-1-1=K-2 by omega,farZero] at secondHigh
  have bounded := admissible.2.2.1 1 (by omega)
  have reflectedBit := carry_bounded (columnSum u K) K
    admissible.2.2.1 (K-2) (by omega)
  have secondValue :
      columnSum u K 1=2+4*carry (columnSum v K) (K-1) := by omega
  have reflected :
      carry (columnSum u K) (K-2)=carry (columnSum v K) (K-1) := by omega
  have lowTwo : carry (columnSum u K) 2=0 := by
    change (columnSum u K 1+carry (columnSum u K) 1)/10=0
    rw [lowOne,Nat.add_zero]
    omega
  exact ⟨original,u,before,edge,flat,headSeven,lowOne,lowTwo,
    farZero,units,leading,secondValue,reflected⟩

/-- Refine the SAME supplied t-4 witness inside the previous result.
The complete old result comes first; the flat branch remains literal. -/
theorem same_supplied_zero_earlier_seven_image
    (t W : Nat) (w : Nat → Nat) (time : 110≤t)
    (held : ActualEarlierFiveNineTenNineAt t W w) :
    ActualEarlierFiveNineTenNineAt t W w ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
    ∃ (v : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-4)) v K ∧
      SameIncomingDigits v w K W ∧ 5≤K ∧
      Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
      ((K=W ∧ carry (columnSum v K) K=0 ∧
          FlatFiveNineTenNineAt (columnSum v K) K) ∨
       (K+1=W ∧ carry (columnSum v K) K=1 ∧
          GrowingFiveNineTenNineAt (columnSum v K) K ∧
          SevenImageOfGrowingZeroAt t K v)) := by
  have original := held
  obtain ⟨currentMem,v,K,canonical,edge,room,previousMem,modes⟩ := held
  refine ⟨original,currentMem,v,K,canonical,edge,room,previousMem,?_⟩
  rcases modes with flat | ⟨width,growing,ports⟩
  · exact Or.inl flat
  · have image := same_growing_zero_seven_image t K v time canonical room ports
    exact Or.inr ⟨width,growing,image.1,image.2⟩

#print axioms SevenImageOfGrowingZeroAt
#print axioms same_growing_zero_seven_image
#print axioms same_supplied_zero_earlier_seven_image

end Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
