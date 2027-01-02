import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
import P196.Direct196Overflow.ForwardPrefix

/-! SOURCE_ONLY_UNCOMPILED. SAME actual head14/second18 count0 ancestry.
The complete C12 supplier stays literal. Both earlier head3/flat and
head16/growing alternatives remain; no global exclusion is claimed. -/
namespace Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Direct196Overflow.ForwardPrefix

set_option autoImplicit false
set_option Elab.async false

def SevenImageModes (K L : Nat) (u w : Nat → Nat) : Prop :=
  (K=L ∧ carry (columnSum u K) K=0 ∧ columnSum u K 0=3 ∧
    carry (columnSum u K) (K-1)=1 ∧ w 0=3 ∧ w (L-1)=4) ∨
  (K+1=L ∧ carry (columnSum u K) K=1 ∧ columnSum u K 0=16 ∧
    w 0=6 ∧ w (L-1)=1)

theorem canonical_seven_image
    (n N K L : Nat) (u w : Nat → Nat)
    (before : Canonical n u K) (after : Canonical N w L)
    (stepEquation : step n=N) (head : columnSum w L 0=7) :
    SameIncomingDigits u w K L ∧ SevenImageModes K L u w := by
  have incoming := canonical_step_digits n N K L u w before after stepEquation
  have zeroRoom : 0<K := before.1
  have lastRoom : K-1<K := by omega
  have symmetry : columnSum u K (K-1)=columnSum u K 0 := by
    simpa only [show K-1-(K-1)=0 by omega] using
      columnSum_symmetric u K (K-1) lastRoom
  have lastIndex : K-1+1=K := by omega
  have bit := incoming.carry_bounds (K-1) (by omega)
  rcases incoming.digits with ⟨flat,width,digits⟩ | ⟨growing,width,digits⟩
  · subst L
    have units := digits 0 zeroRoom
    have leading := digits (K-1) lastRoom
    have quotient :
        (columnSum u K (K-1)+carry (columnSum u K) (K-1))/10=0 := by
      have cell : carry (columnSum u K) (K-1+1)=
          (columnSum u K (K-1)+carry (columnSum u K) (K-1))/10 := rfl
      rw [lastIndex,flat] at cell
      exact cell.symm
    have target : w 0+w (K-1)=7 := by
      simpa only [columnSum,reflected,Nat.sub_zero] using head
    change (columnSum u K 0+carry (columnSum u K) 0)%10=w 0 at units
    change (columnSum u K (K-1)+carry (columnSum u K) (K-1))%10=
      w (K-1) at leading
    have zero : carry (columnSum u K) 0=0 := rfl
    rw [zero,Nat.add_zero] at units
    rw [symmetry] at leading quotient
    have three : columnSum u K 0=3 := by omega
    have reflectedOne : carry (columnSum u K) (K-1)=1 := by omega
    have unitsThree : w 0=3 := by omega
    have leadingFour : w (K-1)=4 := by omega
    exact ⟨incoming,Or.inl ⟨rfl,flat,three,reflectedOne,unitsThree,leadingFour⟩⟩
  · subst L
    have leading := digits K (by omega)
    have actualOne : extended (columnSum u K) K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have leadingOne : w K=1 := leading.symm
    have units : (columnSum u K 0)%10=w 0 := by
      have held := digits 0 (by omega)
      simpa only [extended,if_pos zeroRoom,output,carry,Nat.add_zero] using held
    have quotient :
        (columnSum u K (K-1)+carry (columnSum u K) (K-1))/10=1 := by
      have cell : carry (columnSum u K) (K-1+1)=
          (columnSum u K (K-1)+carry (columnSum u K) (K-1))/10 := rfl
      rw [lastIndex,growing] at cell
      exact cell.symm
    rw [symmetry] at quotient
    have target : w 0+w K=7 := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have unitsSix : w 0=6 := by omega
    have sixteen : columnSum u K 0=16 := by omega
    exact ⟨incoming,Or.inr ⟨rfl,growing,sixteen,unitsSix,leadingOne⟩⟩

theorem second_eighteen_from_fourteen_image
    (n K : Nat) (w z : Nat → Nat)
    (before : Canonical n w K) (room : 2≤K)
    (edge : SameIncomingDigits w z K K)
    (flat : carry (columnSum w K) K=0)
    (head : columnSum w K 0=7)
    (far : carry (columnSum w K) (K-1)=0)
    (second : columnSum z K 1=18) :
    columnSum w K 1=9 ∧ carry (columnSum w K) 1=0 ∧
    carry (columnSum w K) 2=0 ∧ carry (columnSum w K) (K-2)=0 := by
  have ad := NormalizationBridge.canonical_admissible n w K before
  have lowOne : carry (columnSum w K) 1=0 := by
    change (columnSum w K 0+0)/10=0
    rw [head]
  have secondRow :=
    (folded_emission_no_overflow (columnSum w K) K 1 (by omega)
      ad.2.2.2.1 flat).symm.trans (edge.columns 1 (by omega))
  rw [show K-1-1=K-2 by omega,lowOne,Nat.add_zero,second] at secondRow
  have secondHigh := (folded_carry_transition (columnSum w K) K 1
    (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 by omega,far] at secondHigh
  have bounded := ad.2.2.1 1 (by omega)
  have reflectedBit := carry_bounded (columnSum w K) K
    ad.2.2.1 (K-2) (by omega)
  have nine : columnSum w K 1=9 := by omega
  have farTwo : carry (columnSum w K) (K-2)=0 := by omega
  have lowTwo : carry (columnSum w K) 2=0 := by
    change (columnSum w K 1+carry (columnSum w K) 1)/10=0
    rw [nine,lowOne]
  exact ⟨nine,lowOne,lowTwo,farTwo⟩

def SevenEarlierAt (s : Nat) (w : Nat → Nat) : Prop :=
  ∃ (u : Nat → Nat) (J : Nat),
    Canonical (orbit 196 (s-2)) u J ∧
    SameIncomingDigits u w J (ActualWidth s) ∧
    SevenImageModes J (ActualWidth s) u w

def FourteenEighteenEarlierAt (s : Nat) : Prop :=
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
    SevenEarlierAt s w

theorem same_supplied_fourteen_eighteen_earlier
    (s : Nat) (late : 102≤s)
    (held : FourteenCanonicalImageAt s)
    (second : ActualColumns s 1=18) :
    FourteenCanonicalImageAt s ∧ FourteenEighteenEarlierAt s := by
  have original := held
  obtain ⟨w,z,before,after,mapped,edge,flat,head,far,units,leading⟩ := held
  have room := (late_prefix_mem (s-1) (ActualWidth s) w before
    (show 100≤s-1 by omega)).1
  have targetSecond : columnSum z (ActualWidth s) 1=18 :=
    (mapped 1 (by omega)).trans second
  obtain ⟨nine,lowOne,lowTwo,farTwo⟩ :=
    second_eighteen_from_fourteen_image (orbit 196 (s-1)) (ActualWidth s)
      w z before (by omega) edge flat head far targetSecond
  obtain ⟨u,J,previous⟩ := canonical_exists (orbit 196 (s-2))
    (orbit_positive 196 (by decide) (s-2))
  have stepEquation : step (orbit 196 (s-2))=orbit 196 (s-1) := by
    calc
      step (orbit 196 (s-2))=orbit 196 (s-2+1) := rfl
      _=orbit 196 (s-1) := by rw [show s-2+1=s-1 by omega]
  obtain ⟨earlierEdge,modes⟩ := canonical_seven_image
    (orbit 196 (s-2)) (orbit 196 (s-1)) J (ActualWidth s) u w
    previous before stepEquation head
  exact ⟨original,w,z,before,after,mapped,edge,flat,head,far,units,leading,
    nine,lowOne,lowTwo,farTwo,u,J,previous,earlierEdge,modes⟩

theorem same_supplied_count_zero_fourteen_eighteen_history
    (t L W : Nat) (d e g : Nat → Nat)
    (time : 110≤t) (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
    ∀ r count : Nat,t-3=r+3*count → count=0 →
      ∀ s : Nat,r=s+2 → ActualHead s=14 → ActualColumns s 1=18 →
        FourteenCanonicalImageAt s ∧ FourteenEighteenEarlierAt s := by
  refine ⟨held,?_⟩
  intro r count clock zeroCount s entryClock head second
  have late : 102≤s := by omega
  have image := actual_fourteen_canonical_image s (by omega) head
  exact same_supplied_fourteen_eighteen_earlier s late image second

#print axioms SevenImageModes
#print axioms canonical_seven_image
#print axioms second_eighteen_from_fourteen_image
#print axioms SevenEarlierAt
#print axioms FourteenEighteenEarlierAt
#print axioms same_supplied_fourteen_eighteen_earlier
#print axioms same_supplied_count_zero_fourteen_eighteen_history

end Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
