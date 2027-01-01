import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The remaining a=1,u=1 boundary row has actual prefix [10,14,7,9,9,16+z].
The saved four-prefix helper keeps both SAME nongrowing source fourths9/14.
The prior actual large-fourth cut removes14; the output-nine fifth keeps
both source9/14 alternatives. The original SevenThree growing predecessor,
growing_source_balance and growing_output_bounds give the new sixth upper
bound on both alternatives. No inverse query, finite table, provider reproof,
forward evaluator or native invocation is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice (prefix_four image_four)
open Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196TwoFourteenOuterOneZero
open P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "boundaryHighTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "boundaryHighSaved[" n:ident "]" : term => do
  let supplier :=
    `P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion
  let space :=
    `P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

theorem actual_five_seven_three_nine_fifth_sixth_upper_bound
    (t W b V : Nat) (d : Nat → Nat)
    (room : 7≤W) (bbit : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,3,9,9+5*b,V]) :
    V≤11+5*b := by
  have d0 : columnSum d W 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have d1 : columnSum d W 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have d2 : columnSum d W 2=3 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have d3 : columnSum d W 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have d4 : columnSum d W 4=9+5*b :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have d5 : columnSum d W 5=V :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have head4 : wordPrefix (columnSum d W) 4=[5,7,3,4+5*1] := by
    rw [prefix_four,d0,d1,d2,d3]
  obtain ⟨f,K,alpha,beta,r,n,canF,same,_roomK,_nextF,mapF,one,
    _alphaBit,_betaBit,rbit,nbit,source,ports⟩ :=
    actual_five_family_five_seven_three_growing_predecessor
      t W 1 d (by decide) (by omega) can head4
  let q := columnSum f K
  have ad : Admissible K q := canonical_admissible _ _ _ canF
  have fit : 6≤K := by omega
  obtain ⟨_low1,_low2,_low3,low4,_high1,_high2,_high3,high4,reverse3⟩ := ports
  have sourceFourth : q 3=8+9*r :=
    congrArg (fun xs : List Nat => xs.getD 3 0) source
  change SevenColumn.carry (q 3) n=r at reverse3
  rw [sourceFourth] at reverse3
  have out4 : nextColumns q K 4=9+5*b := (mapF 4 (by omega)).trans d4
  have out5 : nextColumns q K 5=V := (mapF 5 (by omega)).trans d5
  let m := DecimalDigits.carry q (K-5)
  have mbit : m<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (Nat.sub_le _ _)
    change m≤1 at bound
    omega
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,high4] at reverse4
  have nextReverse : SevenColumn.carry (q 4) m=n := reverse4.symm
  have emission4 := boundaryHighTen[growing_emission] q K 4 ad
    (by decide) (by omega) one
  change nextColumns q K 4=(q 4+DecimalDigits.carry q 4)%10+
    (q 3+DecimalDigits.carry q (K-4))%10 at emission4
  rw [out4,sourceFourth,low4,high4] at emission4
  change 9+5*b=SevenColumn.lowDigit (q 4) r+
    SevenColumn.lowDigit (8+9*r) n at emission4
  have shiftedEmission :
      8+(1+5*b)=SevenColumn.lowDigit (q 4) r+
        SevenColumn.lowDigit (8+9*r) n := by
    calc
      8+(1+5*b)=9+5*b := by omega
      _=SevenColumn.lowDigit (q 4) r+
          SevenColumn.lowDigit (8+9*r) n := emission4
  obtain ⟨fifthSource,lowNext⟩ := growing_source_balance
    8 (1+5*b) r (q 4) n m
    (by omega) (by omega) rbit (by have bound := ad.2.2.1 4 (by omega); omega)
    nbit mbit reverse3 shiftedEmission nextReverse
  have low5 : DecimalDigits.carry q 5=n := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=n
    rw [low4]
    exact lowNext
  have delayed : SevenColumn.carry ((1+5*b)+9*n) m=n := by
    rw [fifthSource] at nextReverse
    exact nextReverse
  have emission5 := boundaryHighTen[growing_emission] q K 5 ad
    (by decide) (by omega) one
  change nextColumns q K 5=(q 5+DecimalDigits.carry q 5)%10+
    (q 4+DecimalDigits.carry q (K-5))%10 at emission5
  rw [out5,low5,fifthSource] at emission5
  change V=SevenColumn.lowDigit (q 5) n+
    SevenColumn.lowDigit ((1+5*b)+9*n) m at emission5
  have upper := (growing_output_bounds (1+5*b) n V (q 5) m
    nbit mbit delayed emission5).2
  omega

theorem actual_ten_fourteen_seven_nine_nine_high_sixth_impossible
    (t W z : Nat) (d : Nat → Nat)
    (room : 6≤W) (zbit : z<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,7,9,9,16+z]) : False := by
  have d0 : columnSum d W 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have d1 : columnSum d W 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have d2 : columnSum d W 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have d3 : columnSum d W 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have d4 : columnSum d W 4=9 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have d5 : columnSum d W 5=16+z :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have adCurrent := canonical_admissible _ _ _ can
  have notSix : W≠6 := by
    intro equal
    have reflection := adCurrent.2.2.2.1 2 (by omega)
    rw [show W-1-2=3 by omega,d2,d3] at reflection
    omega
  have wide : 7≤W := by omega
  have head4 : wordPrefix (columnSum d W) 4=[10,14,7,9] := by
    rw [prefix_four,d0,d1,d2,d3]
  obtain ⟨e,K,canE,widthE,_nextE,mapsE,zeroE,_rawE⟩ :=
    actual_nongrowing_four_relation t W 10 14 7 9 d (by omega) can head4
      (five_family_ten_large_second_nongrowing 14 7 9 (by decide))
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have image := (image_four q K W d (by omega) mapsE).trans head4
  rcases boundaryHighSaved[ten_fourteen_seven_nine_ports]
    q K ad (by omega) zeroE image with
    ⟨source,low4,high4⟩ | ⟨source,_low4,_high4⟩
  · have out4 : nextColumns q K 4=9 := (mapsE 4 (by omega)).trans d4
    have out5 : nextColumns q K 5=16+z := (mapsE 5 (by omega)).trans d5
    have cell4 := boundaryHighTen[ng_cell] q K 4 0 1 9
      ad (by omega) zeroE low4 high4 out4
    obtain ⟨high5,choices⟩ := boundaryHighTen[ng_zero_one_nine]
      (q 4) (DecimalDigits.carry q 5) (DecimalDigits.carry q (K-5)) cell4
    have selected : ∃ b, b<2 ∧ q 4=9+5*b ∧ DecimalDigits.carry q 5=b := by
      rcases choices with ⟨qNine,lowZero⟩ | ⟨qFourteen,lowOne⟩
      · exact ⟨0,by decide,qNine,lowZero⟩
      · exact ⟨1,by decide,qFourteen,lowOne⟩
    obtain ⟨b,bbit,q4,low5⟩ := selected
    have cell5 := boundaryHighTen[ng_cell] q K 5 b 1 (16+z)
      ad (by omega) zeroE low5 high5 out5
    obtain ⟨q5,_high6,_low6⟩ := boundaryHighTen[ng_old_inverse]
      _ _ _ _ _ _ cell5 (by omega) (by omega) (by omega) bbit
    have lower : 17≤q 5 := by omega
    have e0 : q 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have e1 : q 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have e2 : q 2=3 := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have e3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) source
    have wordE : wordPrefix q 6=[5,7,3,9,9+5*b,q 5] := by
      change [q 0,q 1,q 2,q 3,q 4,q 5]=_
      rw [e0,e1,e2,e3,q4]
    have upper := actual_five_seven_three_nine_fifth_sixth_upper_bound
      (t-1) K b (q 5) e (by omega) bbit canE wordE
    omega
  · exact actual_five_seven_three_large_fourth_impossible
      (t-1) K 14 e (by decide) (by omega) canE source

end P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion

#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion.actual_five_seven_three_nine_fifth_sixth_upper_bound
#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion.actual_ten_fourteen_seven_nine_nine_high_sixth_impossible
