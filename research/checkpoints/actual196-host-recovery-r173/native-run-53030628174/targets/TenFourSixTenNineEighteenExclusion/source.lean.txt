import Lean.PrivateName
import P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext

/-! SOURCE_ONLY_UNCOMPILED.
Both original incoming modes of [10,4,6,10,9,18] are impossible.
The growing proof reuses the accepted offset-nine scalar balance; the
nongrowing proof keeps the physical upper carry forced by emitted9.
No inverse/forward table or accepted proof is rerun. -/
namespace P196.Actual196NongrowthAdjacency.TenFourSixTenNineEighteenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false

macro "fixedNeutralCore[" n:ident "]" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
    (`Actual196TwoFourteenOuterOneZero ++ n.getId))).raw⟩

private theorem eighteen_low_zero_high_one_impossible
    (A z : Nat) (hA : A<19) (hz : z<2)
    (reverse : SevenColumn.carry A z=1)
    (emission : 18=lowDigit A 0+lowDigit A z) : False := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at reverse emission
  by_cases below : A<10
  · have aNine : A=9 := by omega
    have zOne : z=1 := by omega
    rw [aNine,zOne] at emission
    omega
  · omega

private theorem nongrowing_dead
    (s : List Nat) (no : NoOverflow [10,4,6,10,9,18] s 0 0) : False := by
  obtain ⟨A0,z0,_s1,_list0,bound0,bit0,reverse0,image0,tail1⟩ := nongrowing_uncons no
  obtain ⟨_value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,_s2,_list1,bound1,bit1,reverse1,image1,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,_s3,_list2,bound2,bit2,reverse2,image2,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨_value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 6 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change z2=0 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,_s4,_list3,bound3,bit3,reverse3,image3,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨_value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 10 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,_s5,_list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    nongrowing_uncons tail4
  obtain ⟨_value4,upper4,lower4⟩ := nine_zero_ports
    A4 z4 bound4 bit4 reverse4 image4
  rw [lower4,upper4] at tail5
  obtain ⟨A5,z5,_s6,_list5,bound5,bit5,reverse5,image5,_tail6⟩ :=
    nongrowing_uncons tail5
  exact eighteen_low_zero_high_one_impossible A5 z5 bound5 bit5 reverse5 image5

private theorem ninth_saturated_scalar
    (F c u v : Nat) (hF : F<19) (hc : c<2) (hu : u<2) (hv : v<2)
    (previous : SevenColumn.carry (9+9*c) u=c)
    (reverse : SevenColumn.carry F v=u)
    (emission : 9=lowDigit F c+lowDigit (9+9*c) u) :
    (F=0 ∧ u=0) ∨ (c=1 ∧ u=1 ∧ F=9 ∧ v=1) := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at previous reverse emission
  rcases (show c=0 ∨ c=1 by omega) with cZero | cOne
  · have uZero : u=0 := by omega
    exact Or.inl ⟨by omega,uZero⟩
  · rcases (show u=0 ∨ u=1 by omega) with uZero | uOne
    · exact Or.inl ⟨by omega,uZero⟩
    · exact Or.inr ⟨cOne,uOne,by omega,by omega⟩

private theorem growing_dead
    (s : List Nat) (tail : OverflowTail [4,6,10,9,18] s 9 0 1) : False := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,hB,hu,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,v,_s3,_list3,hC,hv,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨F,w,_s4,_list4,hF,hw,reverseC,fifth,tail4⟩ := overflow_uncons tail3
  obtain ⟨G,x,_s5,_list5,_hG,hx,reverseF,sixth,_tail5⟩ := overflow_uncons tail4
  have zOne : z=1 := by
    simp only [SevenColumn.carry] at outer
    omega
  have aFourteen : A=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseA second
    omega
  rw [aFourteen,zOne] at reverseA
  rw [aFourteen] at third fourth fifth sixth
  change 6=lowDigit B 1+lowDigit 14 u at third
  change 10=lowDigit C (SevenColumn.carry B 1)+lowDigit B v at fourth
  change 9=lowDigit F (SevenColumn.carry C (SevenColumn.carry B 1))+lowDigit C w at fifth
  change 18=lowDigit G (SevenColumn.carry F (SevenColumn.carry C (SevenColumn.carry B 1)))+lowDigit F x at sixth
  have balance := growing_source_balance 5 1 1 B u v
    (by decide) (by decide) (by decide) hB hu hv reverseA third reverseB
  rw [balance.1] at reverseB
  rw [balance.2,balance.1] at fourth
  have nine := fixedNeutralCore[growing_plus_nine_balance]
    1 u C v w hu hC hv hw reverseB fourth reverseC
  rw [nine.1] at reverseC
  rw [balance.2,nine.2.1,nine.1] at fifth
  rw [balance.2,nine.2.1] at sixth
  rcases ninth_saturated_scalar F v w x hF hv hw hx reverseC reverseF fifth with zero | neutral
  · have digitBound : lowDigit G (SevenColumn.carry F v)<10 :=
      Nat.mod_lt _ (by decide)
    have delayBound : lowDigit F x≤1 := by
      rw [zero.1]
      simp only [SevenColumn.lowDigit]
      omega
    omega
  · have digitBound : lowDigit G (SevenColumn.carry F v)<10 :=
      Nat.mod_lt _ (by decide)
    have delayZero : lowDigit F x=0 := by
      rw [neutral.2.2.1,neutral.2.2.2] <;> decide
    rw [delayZero] at sixth
    omega

theorem supplied_ten_four_six_ten_nine_eighteen_impossible
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 6≤K)
    (word : wordPrefix (nextColumns q K) 6=[10,4,6,10,9,18]) : False := by
  by_cases zero : DecimalDigits.carry q K=0
  · exact nongrowing_dead _ (nongrowing_prefix q K 6 [10,4,6,10,9,18] ad room zero word)
  · have topBit := DecimalDigits.carry_bounded q K ad.2.2.1 K (by omega)
    have one : DecimalDigits.carry q K=1 := by omega
    have headEq := congrArg (fun xs : List Nat => xs.headD 0) word
    change nextColumns q K 0=10 at headEq
    have emitted := folded_emission_overflow q K 0 ad.1 one
    have headImage : nextColumns q K 0=1+lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,one,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using emitted
    have headBound := ad.2.2.1 0 ad.1
    have headValue : q 0=9 := by
      simp only [SevenColumn.lowDigit,Nat.add_zero] at headImage
      omega
    have tail := actual_overflowTail q K 1 5 ad (by decide) (by omega) one
    rw [Nat.sub_self,show K-1+1=K by omega,one] at tail
    change OverflowTail (segment (nextColumns q K) 1 5) (segment q 1 5)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at tail
    have rest := congrArg List.tail word
    change segment (nextColumns q K) 1 5=[4,6,10,9,18] at rest
    rw [rest,headValue] at tail
    change OverflowTail [4,6,10,9,18] (segment q 1 5) 9 0 1 at tail
    exact growing_dead _ tail

theorem actual_ten_four_six_ten_nine_eighteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,10,9,18]) : False := by
  have head := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change columnSum d W 0=10 at head
  change columnSum d W 5=18 at sixth
  have ad := canonical_admissible _ _ _ can
  have notSix : W≠6 := by
    intro six
    have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show W-1-0=5 by omega,head,sixth] at symmetric
    omega
  have wide : 7≤W := by omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 6≤K := by omega
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[10,4,6,10,9,18] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  exact supplied_ten_four_six_ten_nine_eighteen_impossible
    (columnSum e K) K (canonical_admissible _ _ _ ce) sourceRoom image

#print axioms supplied_ten_four_six_ten_nine_eighteen_impossible
#print axioms actual_ten_four_six_ten_nine_eighteen_impossible
end P196.Actual196NongrowthAdjacency.TenFourSixTenNineEighteenExclusion
