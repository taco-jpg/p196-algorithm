import P196.Direct196Nongrowth.TwoEntry1191ZeroGrowingImage

/-!
SOURCE_ONLY_UNCOMPILED.
The first-stage theorem excludes the growing predecessor mode sigma=tau=0.
The appended original four-case completion excludes sigma0/tau1 as well.
Both endpoints refer to the SAME actual v supplied by6e329/4f6a. Sigma1 is
forced; both tau alternatives, both upsilon aliases and the entire flat
predecessor branch remain. The analytic center-compatible candidate is
rejected by these actual-prefix constraints; no new family is asserted.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroPairExcluded

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open SevenColumn.Certificate SevenColumnProjection Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false

/-- Two fixed reductions in the unchanged original tree. They do not
reconstruct its closure or assert an actual occurrence. -/
theorem excluded_zero_chain_prefixes :
    lookupC Agent124.FwdW3.fset (wordCode [7,2,3])=none ∧
    lookupC Agent124.FwdW3.fset (wordCode [14,4,6])=none := by
  constructor <;> rfl

/-- The old ports remain first. Membership is the original retained
actual-row invariant, and both bits are actual carries of that same row. -/
theorem same_growing_zero_not_both_low
    (v : Nat → Nat) (K : Nat)
    (known : Mem Agent124.FwdW3.fset (wordPrefix v 3))
    (ports : GrowingFiveNineTenNineAt v K) :
    GrowingFiveNineTenNineAt v K ∧
    1≤carry v (K-1)+carry v (K-2) ∧
    (carry v (K-1)=0 → carry v (K-2)=1) ∧
    (carry v (K-2)=0 → carry v (K-1)=1) := by
  have original := ports
  obtain ⟨head,_first,sigmaBit,tauBit,_upsilonBit,
    second,_secondOutlet,third,_thirdOutlet,_fourth,_fourthOutlet⟩ := ports
  have forbidden :
      ¬ (carry v (K-1)=0 ∧ carry v (K-2)=0) := by
    intro both
    have secondFour : v 1=4 := by omega
    have thirdSix : v 2=6 := by omega
    have prefixValue : wordPrefix v 3=[14,4,6] := by
      change [v 0,v 1,v 2]=[14,4,6]
      rw [head,secondFour,thirdSix]
    unfold Mem at known
    rw [prefixValue,excluded_zero_chain_prefixes.2] at known
    exact Bool.false_ne_true known
  refine ⟨original,?_,?_,?_⟩ <;> omega

/-- The original supplied record is retained first. This refines exactly
the v/K selected by the existing image consumer, with no new history choice.
The flat alternative is byte-literal; no upsilon bit is selected. -/
theorem same_supplied_zero_earlier_exclude_low_pair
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
          SevenImageOfGrowingZeroAt t K v ∧
          1≤carry (columnSum v K) (K-1)+
            carry (columnSum v K) (K-2))) := by
  obtain ⟨whole,currentMem,v,K,canonical,edge,room,previousMem,modes⟩ :=
    same_supplied_zero_earlier_seven_image t W w time held
  refine ⟨whole,currentMem,v,K,canonical,edge,room,previousMem,?_⟩
  rcases modes with flat | ⟨width,growing,ports,image⟩
  · exact Or.inl flat
  · have restricted := same_growing_zero_not_both_low
      (columnSum v K) K previousMem ports
    exact Or.inr ⟨width,growing,restricted.1,image,restricted.2.1⟩

/-- The other three exact cells of the original four-case split.
Only the first is absent; both sigma1 alternatives remain members. -/
theorem residual_zero_chain_prefixes :
    lookupC Agent124.FwdW3.fset (wordCode [14,4,15])=none ∧
    lookupC Agent124.FwdW3.fset (wordCode [14,13,6])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [14,13,15])=some 0 := by
  exact ⟨rfl,rfl,rfl⟩

/-- Both sigma0 alternatives are now excluded by the SAME retained
membership. Tau and upsilon remain the original unresolved carry bits. -/
theorem same_growing_zero_sigma_one
    (v : Nat → Nat) (K : Nat)
    (known : Mem Agent124.FwdW3.fset (wordPrefix v 3))
    (ports : GrowingFiveNineTenNineAt v K) :
    GrowingFiveNineTenNineAt v K ∧
    carry v (K-1)=1 ∧ v 1=13 ∧ carry v 2=1 := by
  have original := ports
  have firstRestriction := same_growing_zero_not_both_low v K known ports
  obtain ⟨head,_first,sigmaBit,_tauBit,_upsilonBit,
    second,secondOutlet,third,_thirdOutlet,_fourth,_fourthOutlet⟩ := ports
  have nonzero : carry v (K-1)≠0 := by
    intro zero
    have tauOne := firstRestriction.2.2.1 zero
    have secondFour : v 1=4 := by omega
    have thirdFifteen : v 2=15 := by omega
    have prefixValue : wordPrefix v 3=[14,4,15] := by
      change [v 0,v 1,v 2]=[14,4,15]
      rw [head,secondFour,thirdFifteen]
    unfold Mem at known
    rw [prefixValue,residual_zero_chain_prefixes.1] at known
    exact Bool.false_ne_true known
  refine ⟨original,?_,?_,?_⟩ <;> omega

/-- One refinement of the previously selected tuple. Both original
width alternatives and every old port remain before the new sigma1 field. -/
theorem same_supplied_zero_earlier_sigma_one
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
          SevenImageOfGrowingZeroAt t K v ∧
          1≤carry (columnSum v K) (K-1)+
            carry (columnSum v K) (K-2) ∧
          carry (columnSum v K) (K-1)=1)) := by
  obtain ⟨whole,currentMem,v,K,canonical,edge,room,previousMem,modes⟩ :=
    same_supplied_zero_earlier_exclude_low_pair t W w time held
  refine ⟨whole,currentMem,v,K,canonical,edge,room,previousMem,?_⟩
  rcases modes with flat | ⟨width,growing,ports,image,notBothLow⟩
  · exact Or.inl flat
  · have restricted := same_growing_zero_sigma_one
      (columnSum v K) K previousMem ports
    exact Or.inr ⟨width,growing,restricted.1,image,notBothLow,restricted.2.1⟩

#print axioms excluded_zero_chain_prefixes
#print axioms same_growing_zero_not_both_low
#print axioms same_supplied_zero_earlier_exclude_low_pair

#print axioms residual_zero_chain_prefixes
#print axioms same_growing_zero_sigma_one
#print axioms same_supplied_zero_earlier_sigma_one

end Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
