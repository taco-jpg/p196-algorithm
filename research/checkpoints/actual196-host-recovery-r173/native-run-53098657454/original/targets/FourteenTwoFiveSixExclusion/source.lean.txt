import Lean.PrivateName
import P196.Actual196TwoFourteenOuterAncestry
import P196.Actual196NongrowthAdjacency.FourteenTwoFiveNongrowingRows
import P196.Actual196NongrowthAdjacency.ThreeTenFamilyGrowingRestriction
import P196.Actual196NongrowthAdjacency.ThreeTwelveFifteenFifteenGrowingExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Actual six-column exclusion using one E/F/G predecessor chain.
Each clock and each source width is derived at that same canonical row.
The original inverse, actual exclusion, and growing balance suppliers
are reused. No arbitrary raw witness is substituted for an actual row.
-/
namespace P196.Actual196NongrowthAdjacency.FourteenTwoFiveSixExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.FourteenTwoFiveNongrowingRows
open P196.Actual196NongrowthAdjacency.ThreeTenFamilyGrowingRestriction
open P196.Actual196NongrowthAdjacency.ThreeTwelveFifteenFifteenGrowingExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourteenPrefixCongr" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Overflow.ZeroGapASecondActual
    `Direct196Overflow.ZeroGapASecondActual.prefix_congr)).raw⟩

private theorem actual_three_ten_family_growing
    (t W a : Nat) (d : Nat → Nat) (room : 4≤W) (abit : a≤1)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 2=[3,10+2*a]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1=W ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  have positive := actual_width_four_positive t W d room can
  obtain ⟨e,K,ce,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ ce
  change nextWidth q K=W at width
  have upper : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image : wordPrefix (nextColumns q K) 2=[3,10+2*a] :=
    (fourteenPrefixCongr (nextColumns q K) (columnSum d W) W 2
      (by omega) columns).trans word
  have mode : DecimalDigits.carry q K=1 := by
    by_cases zero : DecimalDigits.carry q K=0
    · have equal : K=W := by simpa [nextWidth,zero] using width
      have raw := nongrowing_prefix q K 2 [3,10+2*a]
        ad (by omega) zero image
      have source := Actual196TwoFourteenOuterAncestry.three_ten_plus_nongrowing_prefix
        a (by omega) _ raw
      have first : q 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) source
      have second : q 1=15+a := congrArg (fun xs : List Nat => xs.getD 1 0) source
      have earlierPositive := actual_width_four_positive (t-1) K e (by omega) ce
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
          (t-1) K e earlierPositive (by omega) ce first (by change 11≤q 1; omega))
    · have bounded := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
  have oneMore : K+1=W := by simpa [nextWidth,mode] using width
  exact ⟨e,K,ce,oneMore,width,columns,mode⟩

theorem actual_fourteen_two_five_six_impossible
    (t W a b c u v : Nat) (d : Nat → Nat) (room : 6≤W)
    (abit : a≤1) (bbit : b≤1) (cbit : c≤1) (ubit : u≤1) (vbit : v≤1)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=
      [14,2+9*a,5+9*b,4+9*c,7+9*u,2+9*v]) : False := by
  have first : columnSum d W 0=14 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have sixth : columnSum d W 5=2+9*v :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have reflected := DecimalDigits.columnSum_symmetric d W 0 (by omega)
    rw [show W-1-0=5 by omega,first,sixth] at reflected
    omega
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,P,ce,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have adE : Admissible P (columnSum e P) := canonical_admissible _ _ _ ce
  have modeE : DecimalDigits.carry (columnSum e P) P=0 :=
    forward_head_gt_ten_nongrowing (columnSum e P) P adE
      (by rw [columnsE 0 (by omega),first]; omega)
  have equalE : P=W := by simpa [nextWidth,modeE] using widthE
  subst P
  have imageE6 : wordPrefix (nextColumns (columnSum e W) W) 6=
      [14,2+9*a,5+9*b,4+9*c,7+9*u,2+9*v] :=
    (fourteenPrefixCongr (nextColumns (columnSum e W) W) (columnSum d W) W 6
      room columnsE).trans word
  have imageE4 := congrArg (fun xs : List Nat => xs.take 4) imageE6
  change wordPrefix (nextColumns (columnSum e W) W) 4=
    [14,2+9*a,5+9*b,4+9*c] at imageE4
  have rawE4 := nongrowing_prefix (columnSum e W) W 4
    [14,2+9*a,5+9*b,4+9*c] adE (by omega) modeE imageE4
  have e4 := fourteen_two_five_four_source a b c abit bbit cbit _ rawE4
  have positiveE := actual_width_four_positive (t-1) W e (by omega) ce
  obtain ⟨f,J,cf0,widthF,columnsF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) W e positiveE ce
  have adF : Admissible J (columnSum f J) := canonical_admissible _ _ _ cf0
  have upperF : nextWidth (columnSum f J) J≤J+1 := by
    unfold nextWidth
    split <;> omega
  have imageF4 : wordPrefix (nextColumns (columnSum f J) J) 4=
      [7,1+4*a,2+5*b+10*a,firstFourth a b c] :=
    (fourteenPrefixCongr (nextColumns (columnSum f J) J) (columnSum e W) W 4
      (by omega) columnsF).trans e4
  have impossibleF : ∀ s, OverflowTail [1+4*a,2+5*b+10*a,firstFourth a b c]
      s 16 1 1 → False := by
    intro s history
    obtain ⟨x,z,_r,_list,_bound,zBit,reverse,emit,_tail⟩ := overflow_uncons history
    have lower := (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      7 1 (1+4*a) x z (by decide) zBit reverse emit).1
    omega
  have modeF : DecimalDigits.carry (columnSum f J) J=0 :=
    short_forward_nongrowing 7 [1+4*a,2+5*b+10*a,firstFourth a b c]
      (by decide) (by decide) impossibleF (columnSum f J) J adF
      (by change 4≤J; omega) imageF4
  have equalF : J=W := by simpa [nextWidth,modeF] using widthF
  subst J
  have cf : Canonical (orbit 196 (t-2)) f W := by
    simpa only [Nat.sub_sub] using cf0
  have rawF4 := nongrowing_prefix (columnSum f W) W 4
    [7,1+4*a,2+5*b+10*a,firstFourth a b c] adF (by omega) modeF imageF4
  have f4 := seven_one_four_source a b c abit bbit cbit _ rawF4
  have f2 := congrArg (fun xs : List Nat => xs.take 2) f4
  change wordPrefix (columnSum f W) 2=[3,10+2*a] at f2
  obtain ⟨g,K,cg,oneMore,widthG,columnsG,modeG⟩ :=
    actual_three_ten_family_growing (t-2) W a f (by omega) abit cf f2
  have adG : Admissible K (columnSum g K) := canonical_admissible _ _ _ cg
  have roomG : 6≤K := by omega
  have imageG4 : wordPrefix (nextColumns (columnSum g K) K) 4=
      [3,10+2*a,10+5*a+3*b,15*(1-b)+2*c] :=
    (fourteenPrefixCongr (nextColumns (columnSum g K) K) (columnSum f W) W 4
      (by omega) columnsG).trans f4
  obtain ⟨aOne,bZero,cZero⟩ := growing_three_ten_family_bits
    (columnSum g K) K a b c adG (by omega) modeG abit bbit cbit imageG4
  subst a
  subst b
  subst c
  change wordPrefix (nextColumns (columnSum e W) W) 6=
    [14,11,5,4,7+9*u,2+9*v] at imageE6
  have rawE6 := nongrowing_prefix (columnSum e W) W 6
    [14,11,5,4,7+9*u,2+9*v] adE room modeE imageE6
  have e6 := fourteen_eleven_five_four_six_source u v ubit vbit _ rawE6
  have e5 := congrArg (fun xs : List Nat => xs.take 5) e6
  change wordPrefix (columnSum e W) 5=[7,5,12,11,13+4*u] at e5
  have imageF5 : wordPrefix (nextColumns (columnSum f W) W) 5=[7,5,12,11,13+4*u] :=
    (fourteenPrefixCongr (nextColumns (columnSum f W) W) (columnSum e W) W 5
      (by omega) columnsF).trans e5
  have rawF5 := nongrowing_prefix (columnSum f W) W 5
    [7,5,12,11,13+4*u] adF (by omega) modeF imageF5
  have f5 := seven_five_twelve_eleven_five_source u ubit _ rawF5
  have imageG5 : wordPrefix (nextColumns (columnSum g K) K) 5=[3,12,15,15,6+2*u] :=
    (fourteenPrefixCongr (nextColumns (columnSum g K) K) (columnSum f W) W 5
      (by omega) columnsG).trans f5
  have uOne := growing_first_five_selects_one (columnSum g K) K u adG
    (by omega) modeG ubit imageG5
  subst u
  change wordPrefix (columnSum e W) 6=[7,5,12,11,17,10+5*v] at e6
  have imageF6 : wordPrefix (nextColumns (columnSum f W) W) 6=[7,5,12,11,17,10+5*v] :=
    (fourteenPrefixCongr (nextColumns (columnSum f W) W) (columnSum e W) W 6
      room columnsF).trans e6
  have rawF6 := nongrowing_prefix (columnSum f W) W 6
    [7,5,12,11,17,10+5*v] adF room modeF imageF6
  have f6 := seven_five_twelve_eleven_seventeen_six_source v vbit _ rawF6
  have imageG6 : wordPrefix (nextColumns (columnSum g K) K) 6=[3,12,15,15,8,5+2*v] :=
    (fourteenPrefixCongr (nextColumns (columnSum g K) K) (columnSum f W) W 6
      room columnsG).trans f6
  exact growing_six_impossible (columnSum g K) K 1 v adG roomG modeG
    (by decide) vbit imageG6

#print axioms actual_fourteen_two_five_six_impossible
end P196.Actual196NongrowthAdjacency.FourteenTwoFiveSixExclusion
