import Lean.PrivateName
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilySevenThreeGrowing
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyHighFirstRestriction
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED.
Narrow actual cut for the a=1,u=0 z1 boundary branch.
The original accepted SevenThree growing predecessor and both original
obstruction endpoints are reused through their full guarded interfaces.
No new inverse query, provider proof or finite table is introduced.
The output-nine source alternatives 9 and14 remain until the actual
large-fourth obstruction removes14. The remaining growing sixth is >=8.
-/
namespace P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_four image_four overflow_uncons)
open Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation short_forward_nongrowing)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196TwoFourteenOuterOneZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "boundaryCutTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem five_seven_three_large_growing_impossible
    (V : Nat) (large : 12≤V) (s : List Nat)
    (tail : OverflowTail [7,3,V] s 14 1 1) : False := by
  obtain ⟨A,a,_s1,_hs1,hA,ha,hy1,hv1,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_hs2,hB,hb,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,c,_s3,_hs3,_hD,hc,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨aform,alow⟩ := growing_source_balance 5 2 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy1 hv1 hy2
  rw [alow,aform] at hv2
  rw [aform] at hy2
  obtain ⟨bform,blow⟩ := growing_source_balance 2 1 a B b c
    (by decide) (by decide) ha hB hb hc hy2 hv2 hy3
  rw [alow,blow,bform] at hv3
  rw [bform] at hy3
  have upper := (growing_output_bounds 1 b V D c hb hc hy3 hv3).2
  omega

theorem actual_five_seven_three_large_fourth_impossible
    (t W V : Nat) (d : Nat → Nat)
    (large : 12≤V) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[5,7,3,V]) : False := by
  obtain ⟨e,K,canE,widthE,_nextE,_mapsE,_zeroE,rawE⟩ :=
    actual_nongrowing_four_relation t W 5 7 3 V d room can word
      (short_forward_nongrowing 5 [7,3,V] (by decide) (by decide)
        (fun s => five_seven_three_large_growing_impossible V large s))
  obtain ⟨u,positive,source⟩ :=
    five_family_five_seven_three_nongrowing_source V (by omega)
      (wordPrefix (columnSum e K) 4) rawE
  exact actual_five_family_two_thirteen_eleven_positive_impossible
    (t-1) K u e positive (by omega) canE source

private theorem seventeen_reverse_delay
    (X l n m : Nat) (bound : X≤18) (lbit : l≤1) (nbit : n<2) (mbit : m≤1)
    (balance : X+n=9+10*l) (reverse : n=(X+m)/10) :
    8+10*n≤X+m := by
  rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;>
    rcases (show l=0 ∨ l=1 by omega) with rfl | rfl <;> omega

private theorem growing_seventeen_lower_sixth
    (q : Nat → Nat) (K r n : Nat) (ad : Admissible K q) (room : 6≤K)
    (one : DecimalDigits.carry q K=1) (nbit : n<2)
    (thirdSource : q 3=8+9*r)
    (low4 : DecimalDigits.carry q 4=r)
    (high3 : DecimalDigits.carry q (K-3)=r)
    (high4 : DecimalDigits.carry q (K-4)=n)
    (fifth : nextColumns q K 4=17) :
    8≤nextColumns q K 5 := by
  have low5bit := DecimalDigits.carry_bounded q K ad.2.2.1 5 (by omega)
  have high5bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (Nat.sub_le _ _)
  have emission4 := next_column_overflow_interior q K 4 (by decide) (by omega)
    ad.2.2.2.1 one
  change nextColumns q K 4+10*(DecimalDigits.carry q 5+
      DecimalDigits.carry q (K-4+1))=
    q 4+q 3+DecimalDigits.carry q 4+DecimalDigits.carry q (K-4) at emission4
  have far4 : K-4+1=K-3 := by omega
  rw [fifth,far4,high3,thirdSource,low4,high4] at emission4
  have balance : q 4+n=9+10*DecimalDigits.carry q 5 := by omega
  have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  have index4 : K-1-4=K-5 := by omega
  rw [index4,high4] at reverse
  have delay := seventeen_reverse_delay (q 4) (DecimalDigits.carry q 5) n
    (DecimalDigits.carry q (K-5)) (ad.2.2.1 4 (by omega)) low5bit nbit high5bit
    balance reverse
  have emission5 := next_column_overflow_interior q K 5 (by decide) (by omega)
    ad.2.2.2.1 one
  change nextColumns q K 5+10*(DecimalDigits.carry q 6+
      DecimalDigits.carry q (K-5+1))=
    q 5+q 4+DecimalDigits.carry q 5+DecimalDigits.carry q (K-5) at emission5
  have far5 : K-5+1=K-4 := by omega
  rw [far5,high4] at emission5
  have nextLow := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).1
  have residueNonnegative : 10*DecimalDigits.carry q 6≤q 5+DecimalDigits.carry q 5 := by
    change 10*((q 5+DecimalDigits.carry q 5)/10)≤q 5+DecimalDigits.carry q 5
    omega
  omega

theorem actual_five_seven_three_nine_seventeen_sixth_lower_bound
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,3,9,17,V]) : 8≤V := by
  have d0 : columnSum d W 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have d1 : columnSum d W 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have d2 : columnSum d W 2=3 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have d3 : columnSum d W 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have d4 : columnSum d W 4=17 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have d5 : columnSum d W 5=V := congrArg (fun xs : List Nat => xs.getD 5 0) word
  have room7 : 7≤W := by
    by_cases six : W=6
    · subst W
      have ad := canonical_admissible _ _ _ can
      have sym := ad.2.2.2.1 2 (by decide)
      change columnSum d 6 2=columnSum d 6 3 at sym
      rw [d2,d3] at sym
      omega
    omega
  have head4 : wordPrefix (columnSum d W) 4=[5,7,3,4+5*1] := by
    rw [prefix_four,d0,d1,d2,d3]
  obtain ⟨e,K,a,b,r,n,canE,widthE,_roomE,_nextE,mapsE,oneE,
    _abit,_bbit,_rbit,nbit,source,ports⟩ :=
    actual_five_family_five_seven_three_growing_predecessor
      t W 1 d (by decide) (by omega) can head4
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have q3 : q 3=8+9*r := congrArg (fun xs : List Nat => xs.getD 3 0) source
  obtain ⟨_low1,_low2,_low3,low4,_high1,_high2,high3,high4,_reverse⟩ := ports
  have image4 : nextColumns q K 4=17 := (mapsE 4 (by omega)).trans d4
  have image5 : nextColumns q K 5=V := (mapsE 5 (by omega)).trans d5
  have lower := growing_seventeen_lower_sixth q K r n ad (by omega) oneE nbit
    q3 low4 high3 high4 image4
  simpa only [image5] using lower

private theorem ten_fourteen_seven_nine_ports
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (zero : DecimalDigits.carry q K=0)
    (word : wordPrefix (nextColumns q K) 4=[10,14,7,9]) :
    (wordPrefix q 4=[5,7,3,9] ∧
      DecimalDigits.carry q 4=0 ∧ DecimalDigits.carry q (K-4)=1) ∨
    (wordPrefix q 4=[5,7,3,14] ∧
      DecimalDigits.carry q 4=1 ∧ DecimalDigits.carry q (K-4)=1) := by
  have y0 : nextColumns q K 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have y1 : nextColumns q K 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have y2 : nextColumns q K 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have y3 : nextColumns q K 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have cell0 := boundaryCutTen[ng_cell] q K 0 0 0 10 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0,high1,low1⟩ := boundaryCutTen[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=5 at q0
  change DecimalDigits.carry q (K-1)=0 at high1
  change DecimalDigits.carry q 1=0 at low1
  have cell1 := boundaryCutTen[ng_cell] q K 1 0 0 14 ad (by omega) zero low1 high1 y1
  obtain ⟨q1,high2,low2⟩ := boundaryCutTen[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=7 at q1
  change DecimalDigits.carry q (K-2)=0 at high2
  change DecimalDigits.carry q 2=0 at low2
  have cell2 := boundaryCutTen[ng_cell] q K 2 0 0 7 ad (by omega) zero low2 high2 y2
  obtain ⟨q2,high3,low3⟩ := boundaryCutTen[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=3 at q2
  change DecimalDigits.carry q (K-3)=1 at high3
  change DecimalDigits.carry q 3=0 at low3
  have cell3 := boundaryCutTen[ng_cell] q K 3 0 1 9 ad (by omega) zero low3 high3 y3
  obtain ⟨high4,choices⟩ := boundaryCutTen[ng_zero_one_nine] _ _ _ cell3
  rcases choices with ⟨q3,low4⟩ | ⟨q3,low4⟩
  · refine Or.inl ⟨?_,low4,high4⟩
    rw [prefix_four,q0,q1,q2,q3]
  · refine Or.inr ⟨?_,low4,high4⟩
    rw [prefix_four,q0,q1,q2,q3]

theorem actual_ten_fourteen_seven_nine_fourteen_small_sixth_impossible
    (t W V : Nat) (d : Nat → Nat)
    (room : 6≤W) (positive : 1≤V) (small : V≤12) (notNine : V≠9)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,7,9,14,V]) : False := by
  have d0 : columnSum d W 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have d1 : columnSum d W 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have d2 : columnSum d W 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have d3 : columnSum d W 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have d4 : columnSum d W 4=14 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have d5 : columnSum d W 5=V := congrArg (fun xs : List Nat => xs.getD 5 0) word
  have head4 : wordPrefix (columnSum d W) 4=[10,14,7,9] := by
    rw [prefix_four,d0,d1,d2,d3]
  obtain ⟨e,K,canE,widthE,_nextE,mapsE,zeroE,_rawE⟩ :=
    actual_nongrowing_four_relation t W 10 14 7 9 d (by omega) can head4
      (five_family_ten_large_second_nongrowing 14 7 9 (by decide))
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have image := (image_four q K W d (by omega) mapsE).trans head4
  rcases ten_fourteen_seven_nine_ports q K ad (by omega) zeroE image with
    ⟨source,low4,high4⟩ | ⟨source,_low4,_high4⟩
  · have image4 : nextColumns q K 4=14 := (mapsE 4 (by omega)).trans d4
    have image5 : nextColumns q K 5=V := (mapsE 5 (by omega)).trans d5
    have cell4 := boundaryCutTen[ng_cell] q K 4 0 1 14 ad (by omega) zeroE low4 high4 image4
    obtain ⟨q4,high5,low5⟩ := boundaryCutTen[ng_old_inverse] _ _ _ _ _ _ cell4
      (by decide) (by decide) (by decide) (by decide)
    change q 4=17 at q4
    change DecimalDigits.carry q (K-5)=0 at high5
    change DecimalDigits.carry q 5=1 at low5
    have cell5 := boundaryCutTen[ng_cell] q K 5 1 0 V ad (by omega) zeroE low5 high5 image5
    obtain ⟨q5,_high6,_low6⟩ := boundaryCutTen[ng_old_inverse] _ _ _ _ _ _ cell5
      positive (by omega) notNine (by decide)
    have upper : q 5≤5 := by omega
    have e0 : q 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have e1 : q 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have e2 : q 2=3 := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have e3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) source
    have wordE : wordPrefix q 6=[5,7,3,9,17,q 5] := by
      change [q 0,q 1,q 2,q 3,q 4,q 5]=[5,7,3,9,17,q 5]
      rw [e0,e1,e2,e3,q4]
    have lower := actual_five_seven_three_nine_seventeen_sixth_lower_bound
      (t-1) K (q 5) e (by omega) canE wordE
    omega
  · exact actual_five_seven_three_large_fourth_impossible
      (t-1) K 14 e (by decide) (by omega) canE source

end P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion

#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_five_seven_three_large_fourth_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_five_seven_three_nine_seventeen_sixth_lower_bound
#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_ten_fourteen_seven_nine_fourteen_small_sixth_impossible
