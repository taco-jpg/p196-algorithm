import Lean.PrivateName
import P196.Actual196TwoFourteenOuterDescent
import P196.Actual196FiveFamilyFinalFBalances

/-! SOURCE_ONLY_UNCOMPILED. A SAME-actual continuation of [10,18,9,3,1+9u].
The accepted [11,16] and [5,7,14] exclusions are called directly.
Both growing fifth alternatives 4+u and 13+u remain. No inverse or
forward enumeration, accepted-provider rebuild, or native call is used. -/
namespace P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "outerMiddleForCThree[" n:ident "]" : term => do
  let owner := `P196.Actual196TwoFourteenOuterMiddleRows
  let declaration := `Actual196TwoFourteenOuterAncestry ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore owner declaration)).raw⟩

-- Reuse the original accepted complete five-column image contract.
private theorem image_five
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 5≤W)
    (map : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d W) 5 := by
  exact Actual196FiveFamilyFinalF.image_five q K W d room map

private theorem actual_nongrowing_five
    (t W : Nat) (d : Nat → Nat) (p : List Nat)
    (room : 6≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=p)
    (mode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=p → DecimalDigits.carry q K=0) :
    ∃ e, PreviousColumnRow t W d e W 0 ∧
      NoOverflow p (wordPrefix (columnSum e W) 5) 0 0 := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,width,map⟩ := ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have maxWidth : W≤K+1 := by rw [← width]; unfold nextWidth; split <;> omega
  have image := (image_five q K W d (by omega) map).trans word
  have zero := mode q K ad (by omega) image
  change DecimalDigits.carry (columnSum e K) K=0 at zero
  have same : K=W := by simpa [nextWidth,zero] using width
  subst K
  exact ⟨e,⟨canE,width,map,zero⟩,
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix (columnSum e W) W 5 p ad (by omega) zero image⟩

private theorem eighteen_zero_ports
    (a z : Nat) (_ha : a<19) (hz : z<2)
    (back : SevenColumn.carry a z=0)
    (emit : 18=lowDigit a 0+lowDigit a z) :
    a=9 ∧ z=0 ∧ SevenColumn.carry a 0=0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem first_nongrowing_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (relation : NoOverflow [10,18,9,3,1+9*u] s 0 0) :
    s=[5,9,4,11,10+4*u] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons relation
  obtain ⟨eq0,bit0,low0⟩ := nongrowing_inverse_unique 10 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have value0 : A=5 := by simpa using eq0
  have upper0 : p=0 := by simpa using bit0
  rw [low0,upper0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨value1,upper1,low1⟩ := eighteen_zero_ports B q hB hq hy1 hv1
  rw [low1,upper1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value2,upper2,low2⟩ := nine_zero_ports C r hC hr hy2 hv2
  rw [low2,upper2] at tail2
  obtain ⟨D,m,_s4,hs3,hD,hm,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨eq3,bit3,low3⟩ := nongrowing_inverse_unique 3 D 0 1 m
    (by decide) (by decide) (by decide) hD (by decide) hm hy3 hv3
  have value3 : D=11 := by simpa using eq3
  have upper3 : m=1 := by simpa using bit3
  rw [low3,upper3] at tail3
  obtain ⟨E,n,_s5,hs4,hE,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨eq4,_bit4,_low4⟩ := nongrowing_inverse_unique (1+9*u) E 1 1 n
    (by omega) (by omega) (by omega) hE (by decide) hn hy4 hv4
  have value4 : E=10+4*u := by omega
  cases tail4
  simp only [hs0,hs1,hs2,hs3,hs4,value0,value1,value2,value3,value4]

private theorem five_nine_four_eleven_growing_impossible
    (s : List Nat) (tail : OverflowTail [9,4,11] s 14 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,hv2,_tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨valueA,lowA⟩ := growing_source_balance 5 4 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 hy1
  rw [lowA,valueA] at hv1
  rw [valueA] at hy1
  obtain ⟨valueB,lowB,_relation⟩ := growing_equal_balance 4 p B q r hp hB hq hr
    hy1 hv1 hy2
  rw [lowA,lowB,valueB] at hv2
  rw [valueB] at hy2
  have bound := growing_output_bounds 0 q 11 C r hq hr
    (by simpa only [Nat.zero_add] using hy2)
    (by simpa only [Nat.zero_add] using hv2)
  omega

private theorem second_nongrowing_sources
    (u : Nat) (hu : u<2) (s : List Nat)
    (relation : NoOverflow [5,9,4,11,10+4*u] s 0 0) :
    s=[2,9,12,5,5+2*u] ∨ s=[2,14,11,15,4+2*u] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons relation
  obtain ⟨eq0,bit0,low0⟩ := nongrowing_inverse_unique 5 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have value0 : A=2 := by simpa using eq0
  have upper0 : p=1 := by simpa using bit0
  rw [low0,upper0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨upper1,alternatives⟩ := outerMiddleForCThree[nine_zero_one_cases] B q hB hq hy1 hv1
  rw [upper1] at tail1
  rcases alternatives with value1 | value1
  · have low1 : SevenColumn.carry B 0=0 := by rw [value1]; rfl
    rw [low1] at tail1
    obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
    obtain ⟨eq2,bit2,low2⟩ := nongrowing_inverse_unique 4 C 0 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
    have value2 : C=12 := by simpa using eq2
    have upper2 : r=0 := by simpa using bit2
    rw [low2,upper2] at tail2
    obtain ⟨D,m,_s4,hs3,hD,hm,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
    obtain ⟨eq3,bit3,low3⟩ := nongrowing_inverse_unique 11 D 1 0 m
      (by decide) (by decide) (by decide) hD (by decide) hm hy3 hv3
    have value3 : D=5 := by simpa using eq3
    have upper3 : m=0 := by simpa using bit3
    rw [low3,upper3] at tail3
    obtain ⟨E,n,_s5,hs4,hE,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
    obtain ⟨eq4,_bit4,_low4⟩ := nongrowing_inverse_unique (10+4*u) E 0 0 n
      (by omega) (by omega) (by omega) hE (by decide) hn hy4 hv4
    have value4 : E=5+2*u := by omega
    cases tail4
    left
    simp only [hs0,hs1,hs2,hs3,hs4,value0,value1,value2,value3,value4]
  · have low1 : SevenColumn.carry B 0=1 := by rw [value1]; rfl
    rw [low1] at tail1
    obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
    obtain ⟨eq2,bit2,low2⟩ := nongrowing_inverse_unique 4 C 1 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
    have value2 : C=11 := by simpa using eq2
    have upper2 : r=1 := by simpa using bit2
    rw [low2,upper2] at tail2
    obtain ⟨D,m,_s4,hs3,hD,hm,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
    obtain ⟨eq3,bit3,low3⟩ := nongrowing_inverse_unique 11 D 1 1 m
      (by decide) (by decide) (by decide) hD (by decide) hm hy3 hv3
    have value3 : D=15 := by simpa using eq3
    have upper3 : m=0 := by simpa using bit3
    rw [low3,upper3] at tail3
    obtain ⟨E,n,_s5,hs4,hE,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
    obtain ⟨eq4,_bit4,_low4⟩ := nongrowing_inverse_unique (10+4*u) E 1 0 n
      (by omega) (by omega) (by omega) hE (by decide) hn hy4 hv4
    have value4 : E=4+2*u := by omega
    cases tail4
    right
    simp only [hs0,hs1,hs2,hs3,hs4,value0,value1,value2,value3,value4]

private theorem two_fourteen_growing_impossible
    (a b c : Nat) (s : List Nat) (tail : OverflowTail [14,a,b,c] s 11 1 1) :
    False := by
  obtain ⟨A,p,_s1,_shape,_hA,hp,back,emit,_rest⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  have bounds := growing_output_bounds 2 1 14 A p (by decide) hp back emit
  omega

private theorem two_fourteen_nongrowing_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (relation : NoOverflow [2,14,11,15,4+2*u] s 0 0) :
    s=[1,7,5,17,11+u] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons relation
  obtain ⟨eq0,bit0,low0⟩ := nongrowing_inverse_unique 2 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have value0 : A=1 := by simpa using eq0
  have upper0 : p=0 := by simpa using bit0
  rw [low0,upper0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨eq1,bit1,low1⟩ := nongrowing_inverse_unique 14 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have value1 : B=7 := by simpa using eq1
  have upper1 : q=0 := by simpa using bit1
  rw [low1,upper1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨eq2,bit2,low2⟩ := nongrowing_inverse_unique 11 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have value2 : C=5 := by simpa using eq2
  have upper2 : r=1 := by simpa using bit2
  rw [low2,upper2] at tail2
  obtain ⟨D,m,_s4,hs3,hD,hm,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨eq3,bit3,low3⟩ := nongrowing_inverse_unique 15 D 0 1 m
    (by decide) (by decide) (by decide) hD (by decide) hm hy3 hv3
  have value3 : D=17 := by simpa using eq3
  have upper3 : m=1 := by simpa using bit3
  rw [low3,upper3] at tail3
  obtain ⟨E,n,_s5,hs4,hE,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨eq4,_bit4,_low4⟩ := nongrowing_inverse_unique (4+2*u) E 1 1 n
    (by omega) (by omega) (by omega) hE (by decide) hn hy4 hv4
  have value4 : E=11+u := by omega
  cases tail4
  simp only [hs0,hs1,hs2,hs3,hs4,value0,value1,value2,value3,value4]

private theorem two_nine_growing_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (tail : OverflowTail [9,12,5,5+2*u] s 11 1 1) :
    ∃ p z r m, p<2 ∧ z<2 ∧ r<2 ∧ m<2 ∧ r≤z ∧ r≤m ∧
      s=[7+9*p,5+9*z,9*r,5+2*u+9*m] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,z,_s2,hs1,hB,hz,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨D,m,_s4,hs3,hD,hm,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨n,hn,hy4⟩ := tail3.outer_carry
  obtain ⟨valueA,lowA⟩ := growing_source_balance 2 7 1 A p z
    (by decide) (by decide) (by decide) hA hp hz hy0 hv0 hy1
  rw [lowA,valueA] at hv1
  rw [valueA] at hy1
  obtain ⟨valueB,lowB⟩ := growing_source_balance 7 5 p B z r
    (by decide) (by decide) hp hB hz hr hy1 hv1 hy2
  rw [lowA,lowB,valueB] at hv2
  rw [valueB] at hy2
  obtain ⟨valueC,lowC,rz⟩ := growing_equal_balance 5 z C r m
    hz hC hr hm hy2 hv2 hy3
  rw [lowA,lowB,lowC,valueC] at hv3
  rw [valueC] at hy3
  have rm : r≤m := by
    simp only [SevenColumn.carry] at hy3
    omega
  obtain ⟨valueD,_lowD⟩ := growing_source_balance 0 (5+2*u) r D m n
    (by omega) (by omega) hr hD hm hn
    (by simpa only [Nat.zero_add] using hy3)
    (by simpa only [Nat.zero_add] using hv3) hy4
  cases tail3
  refine ⟨p,z,r,m,hp,hz,hr,hm,rz,rm,?_⟩
  simp only [hs0,hs1,hs2,hs3,valueA,valueB,valueC,valueD]

private theorem seventeen_after_nine
    (C r m : Nat) (_hC : C<19) (_hr : r<2) (_hm : m<2)
    (previous : SevenColumn.carry 9 r=0)
    (back : SevenColumn.carry C m=r)
    (emit : 17=lowDigit C 1+lowDigit 9 r) :
    C=7 ∧ r=0 ∧ SevenColumn.carry C 1=0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem one_seven_growing_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (tail : OverflowTail [7,5,17,11+u] s 10 1 1) :
    ∃ v, v<2 ∧ s=[15,9,7,4+u+9*v] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,z,_s2,hs1,hB,hz,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨D,v,_s4,hs3,hD,hv,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨n,hn,hy4⟩ := tail3.outer_carry
  obtain ⟨valueA,lowA⟩ := growing_source_balance 1 6 1 A p z
    (by decide) (by decide) (by decide) hA hp hz hy0 hv0 hy1
  rw [lowA,valueA] at hv1
  rw [valueA] at hy1
  obtain ⟨pOne,zZero,valueB,lowB⟩ := growing_minus_one_balance 6 p B z
    (by decide) hp hB hz hy1 hv1
  have A15 : A=15 := by omega
  rw [lowA,lowB,valueB] at hv2
  rw [valueB,zZero] at hy2
  obtain ⟨valueC,rZero,lowC⟩ := seventeen_after_nine C r v hC hr hv hy2 hy3 hv2
  rw [lowA,lowB,lowC,valueC] at hv3
  rw [valueC,rZero] at hy3
  obtain ⟨valueD,_lowD⟩ := growing_source_balance 7 (4+u) 0 D v n
    (by omega) (by omega) (by decide) hD hv hn
    (by simpa using hy3)
    (by
      calc
        7+(4+u)=11+u := by omega
        _=lowDigit D 0+lowDigit 7 v := hv3) hy4
  cases tail3
  refine ⟨v,hv,?_⟩
  simp only [hs0,hs1,hs2,hs3,A15,valueB,valueC,valueD]

private theorem zero_one_zero_impossible
    (A n : Nat) (_hA : A<19) (hn : n<2)
    (back : SevenColumn.carry A n=0)
    (emit : 0=lowDigit A 1+lowDigit A n) : False := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem zero_one_one
    (A n : Nat) (_hA : A<19) (hn : n<2)
    (back : SevenColumn.carry A n=1)
    (emit : 0=lowDigit A 1+lowDigit A n) :
    A=9 ∧ n=1 ∧ SevenColumn.carry A 1=1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem nine_one_one
    (A n : Nat) (_hA : A<19) (hn : n<2)
    (back : SevenColumn.carry A n=1)
    (emit : 9=lowDigit A 1+lowDigit A n) :
    A=14 ∧ n=0 ∧ SevenColumn.carry A 1=1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

def ASelectedFifth (u r m : Nat) : Nat := 10*(1-r)+2+u+4*m
def BSelectedFifth (u v : Nat) : Nat := 10+(3+u+9*v)/2

private theorem eleven_seven_nongrowing_source
    (u z r m : Nat) (hu : u<2) (hz : z<2) (hr : r<2) (hm : m<2)
    (rz : r≤z) (rm : r≤m) (s : List Nat)
    (relation : NoOverflow [11,7,5+9*z,9*r,5+2*u+9*m] s 0 0) :
    z=1 ∧ s=[5,13,16,9+5*r,ASelectedFifth u r m] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons relation
  obtain ⟨eq0,bit0,low0⟩ := nongrowing_inverse_unique 11 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have value0 : A=5 := by simpa using eq0
  have upper0 : p=1 := by simpa using bit0
  rw [low0,upper0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨eq1,bit1,low1⟩ := nongrowing_inverse_unique 7 B 0 1 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have value1 : B=13 := by simpa using eq1
  have upper1 : q=1 := by simpa using bit1
  rw [low1,upper1] at tail1
  obtain ⟨C,j,_s3,hs2,hC,hj,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨eq2,bit2,low2⟩ := nongrowing_inverse_unique (5+9*z) C 1 1 j
    (by omega) (by omega) (by omega) hC (by decide) hj hy2 hv2
  have value2 : C=12+4*z := by omega
  have upper2 : j=z := by omega
  rw [low2,upper2] at tail2
  have zOne : z=1 := by
    by_cases zZero : z=0
    · have rZero : r=0 := by omega
      have bad : NoOverflow [0,5+2*u+9*m] _s3 1 0 := by
        simpa only [zZero,rZero,Nat.mul_zero] using tail2
      obtain ⟨D,n,_rest,_shape,hD,hn,back,emit,_tail⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons bad
      exact False.elim (zero_one_zero_impossible D n hD hn back emit)
    · omega
  have C16 : C=16 := by omega
  rw [zOne] at tail2
  have rCases : r=0 ∨ r=1 := by omega
  refine ⟨zOne,?_⟩
  rcases rCases with rZero | rOne
  · have selected : NoOverflow [0,5+2*u+9*m] _s3 1 1 := by
      simpa only [rZero,Nat.mul_zero] using tail2
    obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons selected
    obtain ⟨value3,upper3,low3⟩ := zero_one_one D n hD hn hy3 hv3
    rw [low3,upper3] at tail3
    obtain ⟨E,b,_s5,hs4,hE,hb,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
    obtain ⟨eq4,_bit4,_low4⟩ := nongrowing_inverse_unique (5+2*u+9*m) E 1 1 b
      (by omega) (by omega) (by omega) hE (by decide) hb hy4 hv4
    have value4 : E=ASelectedFifth u r m := by
      unfold ASelectedFifth
      omega
    cases tail4
    simp only [hs0,hs1,hs2,hs3,hs4,value0,value1,C16,value3,value4,rZero,
      Nat.mul_zero,Nat.add_zero]
  · have mOne : m=1 := by omega
    have selected : NoOverflow [9,5+2*u+9*m] _s3 1 1 := by
      simpa only [rOne,Nat.mul_one] using tail2
    obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons selected
    obtain ⟨value3,upper3,low3⟩ := nine_one_one D n hD hn hy3 hv3
    rw [low3,upper3] at tail3
    obtain ⟨E,b,_s5,hs4,hE,hb,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
    obtain ⟨eq4,_bit4,_low4⟩ := nongrowing_inverse_unique (5+2*u+9*m) E 1 0 b
      (by omega) (by omega) (by omega) hE (by decide) hb hy4 hv4
    have value4 : E=ASelectedFifth u r m := by
      unfold ASelectedFifth
      omega
    cases tail4
    simp only [hs0,hs1,hs2,hs3,hs4,value0,value1,C16,value3,value4,rOne,
      Nat.mul_one]

private theorem ten_fifteen_nongrowing_sources
    (u v : Nat) (hu : u<2) (hv : v<2) (s : List Nat)
    (relation : NoOverflow [10,15,9,7,4+u+9*v] s 0 0) :
    s=[5,7,9,13,BSelectedFifth u v] ∨
      s=[5,7,14,13,(3+u+9*v)/2] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons relation
  obtain ⟨eq0,bit0,low0⟩ := nongrowing_inverse_unique 10 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have value0 : A=5 := by simpa using eq0
  have upper0 : p=0 := by simpa using bit0
  rw [low0,upper0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨eq1,bit1,low1⟩ := nongrowing_inverse_unique 15 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have value1 : B=7 := by simpa using eq1
  have upper1 : q=1 := by simpa using bit1
  rw [low1,upper1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨upper2,alternatives⟩ := outerMiddleForCThree[nine_zero_one_cases] C r hC hr hy2 hv2
  rw [upper2] at tail2
  rcases alternatives with value2 | value2
  · have low2 : SevenColumn.carry C 0=0 := by rw [value2]; rfl
    rw [low2] at tail2
    obtain ⟨D,m,_s4,hs3,hD,hm,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
    obtain ⟨eq3,bit3,low3⟩ := nongrowing_inverse_unique 7 D 0 1 m
      (by decide) (by decide) (by decide) hD (by decide) hm hy3 hv3
    have value3 : D=13 := by simpa using eq3
    have upper3 : m=1 := by simpa using bit3
    rw [low3,upper3] at tail3
    obtain ⟨E,n,_s5,hs4,hE,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
    obtain ⟨eq4,_bit4,_low4⟩ := nongrowing_inverse_unique (4+u+9*v) E 1 1 n
      (by omega) (by omega) (by omega) hE (by decide) hn hy4 hv4
    have value4 : E=BSelectedFifth u v := by
      unfold BSelectedFifth
      omega
    cases tail4
    left
    simp only [hs0,hs1,hs2,hs3,hs4,value0,value1,value2,value3,value4]
  · have low2 : SevenColumn.carry C 0=1 := by rw [value2]; rfl
    rw [low2] at tail2
    obtain ⟨D,m,_s4,hs3,hD,hm,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
    obtain ⟨eq3,bit3,low3⟩ := nongrowing_inverse_unique 7 D 1 1 m
      (by decide) (by decide) (by decide) hD (by decide) hm hy3 hv3
    have value3 : D=13 := by simpa using eq3
    have upper3 : m=0 := by simpa using bit3
    rw [low3,upper3] at tail3
    obtain ⟨E,n,_s5,hs4,hE,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
    obtain ⟨eq4,_bit4,_low4⟩ := nongrowing_inverse_unique (4+u+9*v) E 1 0 n
      (by omega) (by omega) (by omega) hE (by decide) hn hy4 hv4
    have value4 : E=(3+u+9*v)/2 := by omega
    cases tail4
    right
    simp only [hs0,hs1,hs2,hs3,hs4,value0,value1,value2,value3,value4]

def APorts (q : Nat → Nat) (K r m n : Nat) : Prop :=
  r<2 ∧ m<2 ∧ n<2 ∧ r≤m ∧
  r=DecimalDigits.carry q (K-3) ∧ m=DecimalDigits.carry q (K-4) ∧
  n=DecimalDigits.carry q (K-5) ∧
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
    DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5]=
    [0,1,0,1,r,m] ∧
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
    DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
    DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]=[1,0,1,r,m,n]

def BPorts (q : Nat → Nat) (K v n : Nat) : Prop :=
  v<2 ∧ n<2 ∧ v=DecimalDigits.carry q (K-4) ∧
  n=DecimalDigits.carry q (K-5) ∧
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
    DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5]=
    [0,1,1,1,0,v] ∧
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
    DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
    DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]=[1,1,0,0,v,n]

private theorem physical_A_ports
    (q : Nat → Nat) (K u r m : Nat)
    (room : 8≤K) (ad : Admissible K q) (hu : u<2) (hr : r<2) (hm : m<2)
    (rm : r≤m) (top : DecimalDigits.carry q K=1)
    (word : wordPrefix q 5=[11,7,14,9*r,5+2*u+9*m]) :
    ∃ n, APorts q K r m n := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change q 0=11 at h0
  change q 1=7 at h1
  change q 2=14 at h2
  change q 3=9*r at h3
  change q 4=5+2*u+9*m at h4
  have low0 : DecimalDigits.carry q 0=0 := rfl
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+DecimalDigits.carry q 0)/10=1
    rw [h0,low0]
  have low2 : DecimalDigits.carry q 2=0 := by
    change (q 1+DecimalDigits.carry q 1)/10=0
    rw [h1,low1]
  have low3 : DecimalDigits.carry q 3=1 := by
    change (q 2+DecimalDigits.carry q 2)/10=1
    rw [h2,low2]
  have low4 : DecimalDigits.carry q 4=r := by
    change (q 3+DecimalDigits.carry q 3)/10=r
    rw [h3,low3]
    omega
  have low5 : DecimalDigits.carry q 5=m := by
    change (q 4+DecimalDigits.carry q 4)/10=m
    rw [h4,low4]
    omega
  let n := DecimalDigits.carry q (K-5)
  have hn : n<2 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    exact Nat.lt_succ_of_le bit
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,h4] at reverse4
  have high4 : DecimalDigits.carry q (K-4)=m := by
    change DecimalDigits.carry q (K-4)=(5+2*u+9*m+n)/10 at reverse4
    omega
  have reverse3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,h3,high4] at reverse3
  have high3 : DecimalDigits.carry q (K-3)=r := by omega
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,h2,high3] at reverse2
  have high2 : DecimalDigits.carry q (K-2)=1 := by omega
  have reverse1 := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 by omega,h1,high2] at reverse1
  have high1 : DecimalDigits.carry q (K-1)=0 := by simpa using reverse1
  refine ⟨n,hr,hm,hn,rm,high3.symm,high4.symm,rfl,?_,?_⟩
  · rw [low0,low1,low2,low3,low4,low5]
  · rw [top,high1,high2,high3,high4]

private theorem physical_B_ports
    (q : Nat → Nat) (K u v : Nat) (room : 8≤K)
    (ad : Admissible K q) (hu : u<2) (hv : v<2)
    (top : DecimalDigits.carry q K=1)
    (word : wordPrefix q 5=[10,15,9,7,4+u+9*v]) :
    ∃ n, BPorts q K v n := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change q 0=10 at h0
  change q 1=15 at h1
  change q 2=9 at h2
  change q 3=7 at h3
  change q 4=4+u+9*v at h4
  have low0 : DecimalDigits.carry q 0=0 := rfl
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+DecimalDigits.carry q 0)/10=1
    rw [h0,low0]
  have low2 : DecimalDigits.carry q 2=1 := by
    change (q 1+DecimalDigits.carry q 1)/10=1
    rw [h1,low1]
  have low3 : DecimalDigits.carry q 3=1 := by
    change (q 2+DecimalDigits.carry q 2)/10=1
    rw [h2,low2]
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+DecimalDigits.carry q 3)/10=0
    rw [h3,low3]
  have low5 : DecimalDigits.carry q 5=v := by
    change (q 4+DecimalDigits.carry q 4)/10=v
    rw [h4,low4]
    omega
  let n := DecimalDigits.carry q (K-5)
  have hn : n<2 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    exact Nat.lt_succ_of_le bit
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,h4] at reverse4
  have high4 : DecimalDigits.carry q (K-4)=v := by
    change DecimalDigits.carry q (K-4)=(4+u+9*v+n)/10 at reverse4
    omega
  have reverse3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,h3,high4] at reverse3
  have high3 : DecimalDigits.carry q (K-3)=0 := by omega
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,h2,high3] at reverse2
  have high2 : DecimalDigits.carry q (K-2)=0 := by simpa using reverse2
  have reverse1 := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 by omega,h1,high2] at reverse1
  have high1 : DecimalDigits.carry q (K-1)=1 := by simpa using reverse1
  refine ⟨n,hv,hn,high4.symm,rfl,?_,?_⟩
  · rw [low0,low1,low2,low3,low4,low5]
  · rw [top,high1,high2,high3,high4]

private theorem root_width
    (t W u : Nat) (d : Nat → Nat) (room : 4≤W) (_hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,18,9,3,1+9*u]) : 9≤W := by
  have ad := canonical_admissible _ _ _ can
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d W 0=10 at h0
  change columnSum d W 1=18 at h1
  change columnSum d W 2=9 at h2
  change columnSum d W 3=3 at h3
  change columnSum d W 4=1+9*u at h4
  by_cases enough : 9≤W
  · exact enough
  have widths : W=4 ∨ W=5 ∨ W=6 ∨ W=7 ∨ W=8 := by omega
  rcases widths with four | five | six | seven | eight
  · have reflected := ad.2.2.2.1 0 (by omega)
    rw [show W-1-0=3 by omega] at reflected
    omega
  · have reflected := ad.2.2.2.1 1 (by omega)
    rw [show W-1-1=3 by omega] at reflected
    omega
  · have reflected := ad.2.2.2.1 1 (by omega)
    rw [show W-1-1=4 by omega] at reflected
    omega
  · have reflected := ad.2.2.2.1 2 (by omega)
    rw [show W-1-2=4 by omega] at reflected
    omega
  · have reflected := ad.2.2.2.1 3 (by omega)
    rw [show W-1-3=4 by omega] at reflected
    omega

private theorem A_center_bits
    (u r m : Nat) (hu : u<2) (_hr : r<2) (hm : m<2)
    (first : (5+2*u+9*m)%2=0)
    (second : ASelectedFifth u r m%2=0) : u=0 ∧ m=1 := by
  unfold ASelectedFifth at second
  omega

private theorem B_center_bits
    (u v : Nat) (hu : u<2) (hv : v<2)
    (first : (4+u+9*v)%2=0)
    (second : BSelectedFifth u v%2=0) : u=1 ∧ v=1 := by
  have huCases : u=0 ∨ u=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  rcases huCases with rfl | rfl <;> rcases hvCases with rfl | rfl
  all_goals
    unfold BSelectedFifth at second
    omega

def AHistory (t W u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[2,9,12,5,5+2*u] ∧ 10≤W ∧ 2≤t ∧
  ∃ (e h : Nat → Nat) (K r m n : Nat),
    PreviousColumnRow t W d e K 1 ∧ K+1=W ∧ 9≤K ∧
    wordPrefix (columnSum e K) 5=[11,7,14,9*r,5+2*u+9*m] ∧
    APorts (columnSum e K) K r m n ∧
    PreviousColumnRow (t-1) K e h K 0 ∧
    wordPrefix (columnSum h K) 5=[5,13,16,9+5*r,ASelectedFifth u r m] ∧
    (K=9 → u=0 ∧ m=1 ∧ n=r)

def BHistory (t W u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[2,14,11,15,4+2*u] ∧ 10≤W ∧ 3≤t ∧
  ∃ (e f h : Nat → Nat) (K v n : Nat),
    PreviousColumnRow t W d e W 0 ∧
    wordPrefix (columnSum e W) 5=[1,7,5,17,11+u] ∧
    PreviousColumnRow (t-1) W e f K 1 ∧ K+1=W ∧ 9≤K ∧
    wordPrefix (columnSum f K) 5=[10,15,9,7,4+u+9*v] ∧
    BPorts (columnSum f K) K v n ∧
    PreviousColumnRow (t-1-1) K f h K 0 ∧
    wordPrefix (columnSum h K) 5=[5,7,9,13,BSelectedFifth u v] ∧
    (K=9 → u=1 ∧ v=1 ∧ n=0)

private theorem actual_A_history
    (t W u : Nat) (d : Nat → Nat) (room : 9≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,9,12,5,5+2*u]) :
    AHistory t W u d := by
  have adD := canonical_admissible _ _ _ can
  have fifthD := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d W 4=5+2*u at fifthD
  have wide : 10≤W := by
    by_cases enough : 10≤W
    · exact enough
    have nine : W=9 := by omega
    have parity := adD.2.2.2.2 4 (by omega) (by omega)
    rw [fifthD] at parity
    omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,width,map⟩ := ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have maxWidth : W≤K+1 := by rw [← width]; unfold nextWidth; split <;> omega
  have image := (image_five q K W d (by omega) map).trans word
  have one : DecimalDigits.carry q K=1 := by
    by_cases zero : DecimalDigits.carry q K=0
    · have short := congrArg (fun xs : List Nat => xs.take 3) image
      change wordPrefix (nextColumns q K) 3=[2,9,12] at short
      have relation := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 3 [2,9,12] ad (by omega) zero short
      have source := two_nine_twelve_nongrowing_source _ relation
      have oldPositive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive (t-1) K e (by omega) canE
      exact False.elim (actual_one_four_sixteen_impossible
        (t-1) K e oldPositive (by omega) canE source)
    · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
  change DecimalDigits.carry (columnSum e K) K=1 at one
  have same : K+1=W := by simpa [nextWidth,one] using width
  have wideK : 9≤K := by omega
  have frame := growing_prefix_frame 2 [9,12,5,5+2*u] q K ad
    (by change 5≤K; omega) one image
  change q 0=11 ∧ OverflowTail [9,12,5,5+2*u] (segment q 1 4) 11 1 1 at frame
  obtain ⟨p,z,r,m,hp,hz,hr,hm,rz,rm,suffix⟩ :=
    two_nine_growing_source u hu _ frame.2
  have source : wordPrefix q 5=[11,7+9*p,5+9*z,9*r,5+2*u+9*m] := by
    change q 0 :: segment q 1 4=[11,7+9*p,5+9*z,9*r,5+2*u+9*m]
    rw [frame.1,suffix]
  have firstTwo := congrArg (fun xs : List Nat => xs.take 2) source
  change wordPrefix q 2=[11,7+9*p] at firstTwo
  have pZero : p=0 := by
    by_cases zero : p=0
    · exact zero
    have pOne : p=1 := by omega
    have forbidden : wordPrefix q 2=[11,16] := by
      simpa only [pOne] using firstTwo
    exact False.elim (actual_eleven_sixteen_impossible (t-1) K e
      (by omega) canE forbidden)
  have source0 : wordPrefix q 5=[11,7,5+9*z,9*r,5+2*u+9*m] := by
    simpa only [pZero,Nat.mul_zero,Nat.add_zero] using source
  obtain ⟨h,rowH,relationH⟩ := actual_nongrowing_five (t-1) K e
    [11,7,5+9*z,9*r,5+2*u+9*m] (by omega) canE source0 (by
      intro a J adA _roomA imageA
      have head := congrArg (fun xs : List Nat => xs.getD 0 0) imageA
      change nextColumns a J 0=11 at head
      exact Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing a J adA (by omega))
  obtain ⟨zOne,wordH⟩ := eleven_seven_nongrowing_source u z r m hu hz hr hm rz rm
    (wordPrefix (columnSum h K) 5) relationH
  have source1 : wordPrefix q 5=[11,7,14,9*r,5+2*u+9*m] := by
    simpa only [zOne] using source0
  obtain ⟨n,ports⟩ := physical_A_ports q K u r m (by omega) ad hu hr hm rm one source1
  have corner : K=9 → u=0 ∧ m=1 ∧ n=r := by
    intro nine
    have evenE := ad.2.2.2.2 4 (by omega) (by omega)
    have adH := canonical_admissible _ _ _ rowH.1
    have evenH := adH.2.2.2.2 4 (by omega) (by omega)
    have fifthE := congrArg (fun xs : List Nat => xs.getD 4 0) source1
    have fifthH := congrArg (fun xs : List Nat => xs.getD 4 0) wordH
    change q 4=5+2*u+9*m at fifthE
    change columnSum h K 4=ASelectedFifth u r m at fifthH
    rw [fifthE] at evenE
    rw [fifthH] at evenH
    obtain ⟨uZero,mOne⟩ := A_center_bits u r m hu hr hm evenE evenH
    have fields := ports
    rcases fields with ⟨_hr,_hm,_hn,_rm,_rEq,_mEq,nEq,lows,_highs⟩
    have low4 := congrArg (fun xs : List Nat => xs.getD 4 0) lows
    change DecimalDigits.carry q 4=r at low4
    rw [show K-5=4 by omega,low4] at nEq
    exact ⟨uZero,mOne,nEq⟩
  have oldPositive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive (t-1) K e (by omega) canE
  exact ⟨can,word,wide,by omega,e,h,K,r,m,n,
    ⟨canE,width,map,one⟩,same,wideK,source1,ports,rowH,wordH,corner⟩

private theorem actual_B_history
    (t W u : Nat) (d : Nat → Nat) (room : 9≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,14,11,15,4+2*u]) :
    BHistory t W u d := by
  obtain ⟨e,rowE,relationE⟩ := actual_nongrowing_five t W d
    [2,14,11,15,4+2*u] (by omega) can word (by
      intro q K ad hK image
      exact Actual196FourteenSourceEighteenZeroReturn.short_forward_nongrowing 2 [14,11,15,4+2*u] (by decide) (by decide)
        (two_fourteen_growing_impossible 11 15 (4+2*u)) q K ad
        (by simpa using hK) image)
  have wordE := two_fourteen_nongrowing_source u hu
    (wordPrefix (columnSum e W) 5) relationE
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive (t-1) W e (by omega) rowE.1
  obtain ⟨f,K,canF,width,map⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) W e positive rowE.1
  let q := columnSum f K
  have ad : Admissible K q := canonical_admissible _ _ _ canF
  have maxWidth : W≤K+1 := by rw [← width]; unfold nextWidth; split <;> omega
  have image := (image_five q K W e (by omega) map).trans wordE
  have one : DecimalDigits.carry q K=1 := by
    by_cases zero : DecimalDigits.carry q K=0
    · have relation := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 5 [1,7,5,17,11+u]
        ad (by omega) zero image
      obtain ⟨A,p,_rest,shape,hA,hp,back,emit,_tail⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons relation
      obtain ⟨value,_upper,_lower⟩ := nongrowing_inverse_unique 1 A 0 0 p
        (by decide) (by decide) (by decide) hA (by decide) hp back emit
      have AZero : A=0 := by simpa using value
      have head := congrArg (fun xs : List Nat => xs.getD 0 0) shape
      change q 0=A at head
      have leading := ad.2.1
      omega
    · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
  change DecimalDigits.carry (columnSum f K) K=1 at one
  have same : K+1=W := by simpa [nextWidth,one] using width
  have frame := growing_prefix_frame 1 [7,5,17,11+u] q K ad
    (by change 5≤K; omega) one image
  change q 0=10 ∧ OverflowTail [7,5,17,11+u] (segment q 1 4) 10 1 1 at frame
  obtain ⟨v,hv,suffix⟩ := one_seven_growing_source u hu _ frame.2
  have wordF : wordPrefix q 5=[10,15,9,7,4+u+9*v] := by
    change q 0 :: segment q 1 4=[10,15,9,7,4+u+9*v]
    rw [frame.1,suffix]
  have wideK : 9≤K := by
    by_cases enough : 9≤K
    · exact enough
    have eight : K=8 := by omega
    have reflected := ad.2.2.2.1 3 (by omega)
    rw [show K-1-3=4 by omega] at reflected
    have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) wordF
    have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) wordF
    change q 3=7 at fourth
    change q 4=4+u+9*v at fifth
    omega
  obtain ⟨n,ports⟩ := physical_B_ports q K u v (by omega) ad hu hv one wordF
  obtain ⟨h,rowH,relationH⟩ := actual_nongrowing_five (t-1-1) K f
    [10,15,9,7,4+u+9*v] (by omega) canF wordF (by
      intro a J adA roomA imageA
      exact outerMiddleForCThree[five_forward_nongrowing]
        10 15 9 7 (4+u+9*v) 9 0 (by decide) (by decide)
        (ten_fifteen_growing_impossible 9 7 (4+u+9*v))
        a J adA roomA imageA)
  have wordH : wordPrefix (columnSum h K) 5=[5,7,9,13,BSelectedFifth u v] := by
    rcases ten_fifteen_nongrowing_sources u v hu hv
      (wordPrefix (columnSum h K) 5) relationH with good | bad
    · exact good
    · have short := congrArg (fun xs : List Nat => xs.take 3) bad
      change wordPrefix (columnSum h K) 3=[5,7,14] at short
      exact False.elim (Actual196TwoFourteenOuterAncestry.actual_five_seven_fourteen_impossible
        (t-1-1-1) K h (by omega) rowH.1 short)
  have corner : K=9 → u=1 ∧ v=1 ∧ n=0 := by
    intro nine
    have evenF := ad.2.2.2.2 4 (by omega) (by omega)
    have adH := canonical_admissible _ _ _ rowH.1
    have evenH := adH.2.2.2.2 4 (by omega) (by omega)
    have fifthF := congrArg (fun xs : List Nat => xs.getD 4 0) wordF
    have fifthH := congrArg (fun xs : List Nat => xs.getD 4 0) wordH
    change q 4=4+u+9*v at fifthF
    change columnSum h K 4=BSelectedFifth u v at fifthH
    rw [fifthF] at evenF
    rw [fifthH] at evenH
    obtain ⟨uOne,vOne⟩ := B_center_bits u v hu hv evenF evenH
    have fields := ports
    rcases fields with ⟨_hv,_hn,_vEq,nEq,lows,_highs⟩
    have low4 := congrArg (fun xs : List Nat => xs.getD 4 0) lows
    change DecimalDigits.carry q 4=0 at low4
    rw [show K-5=4 by omega,low4] at nEq
    exact ⟨uOne,vOne,nEq⟩
  have oldPositive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive (t-1-1) K f (by omega) canF
  exact ⟨can,word,by omega,by omega,e,f,h,K,v,n,rowE,wordE,
    ⟨canF,width,map,one⟩,same,wideK,wordF,ports,rowH,wordH,corner⟩

def SelectedHistory (t W u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[10,18,9,3,1+9*u] ∧
  u<2 ∧ 10≤W ∧ 4≤t ∧
  ∃ (e f : Nat → Nat),
    PreviousColumnRow t W d e W 0 ∧
    wordPrefix (columnSum e W) 5=[5,9,4,11,10+4*u] ∧
    PreviousColumnRow (t-1) W e f W 0 ∧
    (AHistory (t-1-1) W u f ∨ BHistory (t-1-1) W u f)

theorem actual_ten_eighteen_nine_three_selected_history
    (t W u : Nat) (d : Nat → Nat) (room : 4≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,18,9,3,1+9*u]) :
    SelectedHistory t W u d := by
  have wide := root_width t W u d room hu can word
  obtain ⟨e,rowE,relationE⟩ := actual_nongrowing_five t W d
    [10,18,9,3,1+9*u] (by omega) can word (by
      intro q K ad roomK image
      have short := congrArg (fun xs : List Nat => xs.take 4) image
      change wordPrefix (nextColumns q K) 4=[10,18,9,3] at short
      exact mode_ten_eighteen_four 9 3 q K ad (by omega) short)
  have wordE := first_nongrowing_source u hu (wordPrefix (columnSum e W) 5) relationE
  obtain ⟨f,rowF,relationF⟩ := actual_nongrowing_five (t-1) W e
    [5,9,4,11,10+4*u] (by omega) rowE.1 wordE (by
      intro q K ad roomK image
      have short := congrArg (fun xs : List Nat => xs.take 4) image
      change wordPrefix (nextColumns q K) 4=[5,9,4,11] at short
      exact Actual196FourteenSourceEighteenZeroReturn.short_forward_nongrowing 5 [9,4,11] (by decide) (by decide)
        five_nine_four_eleven_growing_impossible q K ad
        (by change 4≤K; omega) short)
  rcases second_nongrowing_sources u hu (wordPrefix (columnSum f W) 5) relationF
    with aWord | bWord
  · have aHistory := actual_A_history (t-1-1) W u f wide hu rowF.1 aWord
    have width := aHistory.2.2.1
    have clock := aHistory.2.2.2.1
    exact ⟨can,word,hu,width,by omega,e,f,rowE,wordE,rowF,Or.inl aHistory⟩
  · have bHistory := actual_B_history (t-1-1) W u f wide hu rowF.1 bWord
    have width := bHistory.2.2.1
    have clock := bHistory.2.2.2.1
    exact ⟨can,word,hu,width,by omega,e,f,rowE,wordE,rowF,Or.inr bHistory⟩

theorem actual_ten_eighteen_nine_three_width
    (t W u : Nat) (d : Nat → Nat) (room : 4≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,18,9,3,1+9*u]) :
    10≤W := by
  have history := actual_ten_eighteen_nine_three_selected_history t W u d room hu can word
  exact history.2.2.2.1

#print axioms actual_ten_eighteen_nine_three_selected_history
#print axioms actual_ten_eighteen_nine_three_width
end P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory
