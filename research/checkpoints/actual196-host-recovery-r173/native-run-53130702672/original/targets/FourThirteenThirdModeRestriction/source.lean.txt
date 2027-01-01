import P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory

/-! SOURCE_ONLY_NATIVE_PENDING.
Two new bit restrictions for the fifth4/13 branch, composed from original
growing balances and output bounds. The actual theorem retains one selected
predecessor, its complete clock/map/width/mode, and both possible modes. -/
namespace P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn (actual_width_four_positive)
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem two_ten_fourteen_growing_lower
    (r V : Nat) (rBit : r≤1) (s : List Nat)
    (history : OverflowTail [10,14,11+2*r,V] s 11 1 1) :
    4+2*r≤V := by
  obtain ⟨a,p,_s1,_word1,ha,hp,hy1,hv1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨u,hu,reverse1⟩ := tail1.outer_carry
  obtain ⟨aEq,aLow⟩ := growing_source_balance 2 8 1 a p u
    (by decide) (by decide) (by decide) ha hp hu hy1 hv1 reverse1
  rw [aLow,aEq] at tail1
  obtain ⟨b,q,_s2,_word2,hb,hq,hy2,hv2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨v,hv,reverse2⟩ := tail2.outer_carry
  obtain ⟨bEq,bLow⟩ := growing_source_balance 8 6 p b q v
    (by decide) (by decide) hp hb hq hv hy2 hv2 reverse2
  rw [bLow,bEq] at tail2
  obtain ⟨c,w,_s3,_word3,hc,hw,hy3,hv3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  obtain ⟨k,hk,reverse3⟩ := tail3.outer_carry
  have emit3 : 6+(5+2*r)=lowDigit c q+lowDigit (6+9*q) w := by omega
  obtain ⟨cEq,cLow⟩ := growing_source_balance 6 (5+2*r) q c w k
    (by omega) (by omega) hq hc hw hk hy3 emit3 reverse3
  rw [cLow,cEq] at tail3
  obtain ⟨d,z,_s4,_word4,_hd,hz,hy4,hv4,_tail4⟩ :=
    fourThirteenOld[overflow_uncons] tail3
  have lower := (growing_output_bounds (5+2*r) w V d z hw hz hy4 hv4).1
  omega

private theorem one_five_seven_growing_upper
    (r V : Nat) (rBit : r≤1) (s : List Nat)
    (history : OverflowTail [5,7,5+r,V] s 10 1 1) :
    V≤12+r := by
  obtain ⟨a,p,_s1,_word1,ha,hp,hy1,hv1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨u,hu,reverse1⟩ := tail1.outer_carry
  obtain ⟨aEq,aLow⟩ := growing_source_balance 1 4 1 a p u
    (by decide) (by decide) (by decide) ha hp hu hy1 hv1 reverse1
  rw [aLow,aEq] at tail1
  obtain ⟨b,q,_s2,_word2,hb,hq,hy2,hv2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨v,hv,reverse2⟩ := tail2.outer_carry
  obtain ⟨bEq,bLow⟩ := growing_source_balance 4 3 p b q v
    (by decide) (by decide) hp hb hq hv hy2 hv2 reverse2
  rw [bLow,bEq] at tail2
  obtain ⟨c,w,_s3,_word3,hc,hw,hy3,hv3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  obtain ⟨k,hk,reverse3⟩ := tail3.outer_carry
  have emit3 : 3+(2+r)=lowDigit c q+lowDigit (3+9*q) w := by omega
  obtain ⟨cEq,cLow⟩ := growing_source_balance 3 (2+r) q c w k
    (by omega) (by omega) hq hc hw hk hy3 emit3 reverse3
  rw [cLow,cEq] at tail3
  obtain ⟨d,z,_s4,_word4,_hd,hz,hy4,hv4,_tail4⟩ :=
    fourThirteenOld[overflow_uncons] tail3
  have upper := (growing_output_bounds (2+r) w V d z hw hz hy4 hv4).2
  omega

theorem bzero_growing_third_bits
    (r z : Nat) (rBit : r≤1) (zBit : z≤1) (s : List Nat)
    (history : OverflowTail [10,14,11+2*r,5*r+2*z] s 11 1 1) :
    r=1 ∧ z=1 := by
  have lower := two_ten_fourteen_growing_lower r (5*r+2*z) rBit s history
  constructor <;> omega

theorem bone_nongrowing_third_earlier_growing_bits
    (r z : Nat) (rBit : r≤1) (zBit : z≤1) (s : List Nat)
    (history : OverflowTail [5,7,5+r,10+(5+5*r+2*z)/2] s 10 1 1) :
    r=0 ∧ z=0 := by
  have upper := one_five_seven_growing_upper
    r (10+(5+5*r+2*z)/2) rBit s history
  constructor <;> omega

private theorem actual_one_five_seven_upper
    (t L r V : Nat) (d : Nat → Nat)
    (rBit : r≤1) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,5,7,5+r,V]) :
    V≤12+r := by
  have positive := actual_width_four_positive t L d (by omega) can
  have first : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  obtain ⟨e,K,canE,widthE,columnsE,modeE⟩ :=
    actual_head_one_growing_predecessor t L d positive (by omega) can first
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  change DecimalDigits.carry q K=1 at modeE
  have maximum : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image := (fourThirteenOld[image_five] q K L d
    (by omega) columnsE).trans word
  obtain ⟨_outer,tail⟩ := fourThirteenOld[growing_five_frame]
    1 5 7 (5+r) V (by decide) (by decide) q K adE (by omega) modeE image
  exact one_five_seven_growing_upper r V rBit _ tail

def ThirdModeHistory
    (t L b r z : Nat) (d e : Nat → Nat) (K mode : Nat) : Prop :=
  b<2 ∧ r≤1 ∧ z≤1 ∧
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[2,10,14,11+2*r,5*b+5*r+2*z] ∧
  PreviousColumnRow t L d e K mode ∧ mode<2 ∧
  (mode=0 → K=L ∧
    wordPrefix (columnSum e K) 5=[1,5,7,5+r,10+(5*b+5*r+2*z)/2] ∧
    (b=1 → r=0 ∧ z=0)) ∧
  (mode=1 → K+1=L ∧ (b=0 → r=1 ∧ z=1))

theorem actual_four_thirteen_third_mode_history
    (t L b r z : Nat) (d : Nat → Nat)
    (bBit : b<2) (rBit : r≤1) (zBit : z≤1) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[2,10,14,11+2*r,5*b+5*r+2*z]) :
    ∃ e K mode, ThirdModeHistory t L b r z d e K mode := by
  have positive := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d positive can
  let q := columnSum e K
  let mode := DecimalDigits.carry q K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  have modeBound := DecimalDigits.carry_bounded q K
    (fun i hi => by have h := adE.2.2.1 i hi; omega) K (by omega)
  have modeBit : mode<2 := by dsimp [mode]; omega
  change nextWidth q K=L at widthE
  have maximum : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image := (fourThirteenOld[image_five] q K L d
    (by omega) columnsE).trans word
  refine ⟨e,K,mode,bBit,rBit,zBit,can,word,
    ⟨canE,widthE,columnsE,rfl⟩,modeBit,?_,?_⟩
  · intro zero
    change DecimalDigits.carry q K=0 at zero
    have sameWidth : K=L :=
      (show nextWidth q K=K from if_pos zero).symm.trans widthE
    have ng := fourThirteenOld[nongrowing_five] q K
      [2,10,14,11+2*r,5*b+5*r+2*z] adE (by omega) zero image
    have source := four_thirteen_third_nongrowing_source
      b r z bBit rBit zBit (wordPrefix q 5) ng
    refine ⟨sameWidth,source,?_⟩
    intro bOne
    have sourceOne : wordPrefix (columnSum e K) 5=
        [1,5,7,5+r,10+(5+5*r+2*z)/2] := by
      simpa only [bOne] using source
    have upper := actual_one_five_seven_upper
      (t-1) K r (10+(5+5*r+2*z)/2) e rBit (by omega) canE sourceOne
    constructor <;> omega
  · intro one
    change DecimalDigits.carry q K=1 at one
    have width : K+1=L := by simpa [nextWidth,one] using widthE
    refine ⟨width,?_⟩
    intro bZero
    obtain ⟨_outer,tail⟩ := fourThirteenOld[growing_five_frame]
      2 10 14 (11+2*r) (5*b+5*r+2*z)
      (by decide) (by decide) q K adE (by omega) one image
    have tailZero : OverflowTail [10,14,11+2*r,5*r+2*z]
        (segment q 1 4) 11 1 1 := by
      simpa only [bZero,Nat.mul_zero,Nat.zero_add] using tail
    exact bzero_growing_third_bits r z rBit zBit _ tailZero

#print axioms bzero_growing_third_bits
#print axioms bone_nongrowing_third_earlier_growing_bits
#print axioms actual_four_thirteen_third_mode_history
end P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
