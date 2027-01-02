import P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The ordinary1/reflected0 boundary is distinct from Native238's opposite ports.
The original growing-row composition is reused literally through its private owner.
Both supplied admissible rows, full growing map, shifted widths and true reflected
ports remain explicit. Propagation is only used when i+1<K.
-/
namespace P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

macro "originalNineOneZero[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  let owner := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem growing_nine_one_zero_step
    (K W i : Nat) (S P : Nat → Nat)
    (sAd : Admissible K S) (pAd : Admissible W P)
    (width : K+1=W) (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (_positive : 0<i) (room : i+1<K)
    (sourceNine : S i=9) (targetNine : P i=9)
    (sourceLow : carry S i=1)
    (sourceHigh : carry S (K-i)=0) (targetHigh : carry P (W-i)=0) :
    S (i+1)=9 ∧ P (i+1)=9 ∧ carry S (i+1)=1 ∧
    carry S (K-(i+1))=0 ∧ carry P (W-(i+1))=0 := by
  have sourceIndex : K-1-i=K-(i+1) := by omega
  have targetIndex : W-1-i=W-(i+1) := by omega
  have sourceReverse := (folded_carry_transition S K i (by omega) sAd.2.2.2.1).2
  have targetReverse := (folded_carry_transition P W i (by omega) pAd.2.2.2.1).2
  have sourceNextBit := carry_bounded S K sAd.2.2.1 (K-(i+1)) (by omega)
  have targetNextBit := carry_bounded P W pAd.2.2.1 (W-(i+1)) (by omega)
  rw [sourceIndex,sourceNine,sourceHigh] at sourceReverse
  rw [targetIndex,targetNine,targetHigh] at targetReverse
  have sourceNext : carry S (K-(i+1))=0 := by omega
  have targetNext : carry P (W-(i+1))=0 := by omega
  have lowNext : carry S (i+1)=1 := by
    change (S i+carry S i)/10=1
    rw [sourceNine,sourceLow]
  have emission := originalNineOneZero[growing_row] K W S P sAd width growing mapped
    (i+1) (by omega) room
  rw [show (i+1)-1=i by omega,sourceNine,sourceNext,lowNext] at emission
  have pair : P (i+1)=(S (i+1)+1)%10+9 := by
    simpa only [Nat.add_zero] using emission
  have followingReverse := (folded_carry_transition P W (i+1)
    (by omega) pAd.2.2.2.1).2
  have followingBit := carry_bounded P W pAd.2.2.1 (W-1-(i+1)) (by omega)
  rw [targetNext] at followingReverse
  have targetValue : P (i+1)=9 := by omega
  have sourceBound := sAd.2.2.1 (i+1) room
  have sourceValue : S (i+1)=9 := by omega
  exact ⟨sourceValue,targetValue,lowNext,sourceNext,targetNext⟩

theorem growing_nine_one_zero_boundary_from_supplied_index
    (K W i : Nat) (S P : Nat → Nat)
    (sAd : Admissible K S) (pAd : Admissible W P)
    (width : K+1=W) (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (head : S 0≠9) (positive : 0<i) (room : i<K)
    (sourceNine : S i=9) (targetNine : P i=9)
    (sourceLow : carry S i=1)
    (sourceHigh : carry S (K-i)=0) (targetHigh : carry P (W-i)=0) :
    False := by
  have all : ∀ j,i≤j → j<K →
      S j=9 ∧ P j=9 ∧ carry S j=1 ∧ carry S (K-j)=0 ∧ carry P (W-j)=0 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro lower inside
      by_cases first : j=i
      · rw [first]
        exact ⟨sourceNine,targetNine,sourceLow,sourceHigh,targetHigh⟩
      · have earlier := ih (j-1) (by omega) (by omega) (by omega)
        have step := growing_nine_one_zero_step
          K W (j-1) S P sAd pAd width growing mapped
          (by omega) (by omega) earlier.1 earlier.2.1 earlier.2.2.1
          earlier.2.2.2.1 earlier.2.2.2.2
        have index : j-1+1=j := by omega
        simpa only [index] using step
  have terminal := (all (K-1) (by omega) (by omega)).1
  have reflected := sAd.2.2.2.1 0 sAd.1
  simp only [Nat.sub_zero] at reflected
  exact head (reflected.trans terminal)

#print axioms P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary.growing_nine_one_zero_boundary_from_supplied_index
end P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary
