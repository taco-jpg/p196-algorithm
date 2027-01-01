import Lean.PrivateName
import P196.Direct196Overflow.BNineFourteenOneFourthBound

/-! SOURCE_ONLY_UNCOMPILED.
New fifth-column attachment to the retained actual9141 chain.
Root115's complete fourth-column bounds and CP162's original mode exclusions
are reused through their original declarations. The new conclusion eliminates
fourth12, while the earlier fourth11 continuation remains a separate scope.
The three fixed four-column cell attachments follow the attributed Root115
physical-cell pattern; their new fifth-column joins supply the contradiction.
-/
namespace P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (OverflowTail)
open Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four first_three_of_four image_four overflow_uncons
    actual_width_four_positive growing_four_frame)
open Actual196FourteenSourceEighteenZeroReturn
  (short_forward_nongrowing actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineTwelveCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "nineTwelveRZero[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandRZeroIncoming
  let space := `Actual196BandRZeroIncoming
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "nineTwelveBound[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BNineFourteenOneFourthBound
  let space := `Direct196Overflow.BNineFourteenOneFourthBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem one_four_five_one_growing_fifth_lower
    (V : Nat) (s : List Nat)
    (tail : OverflowTail [4,5,1,V] s 10 1 1) : 9≤V := by
  obtain ⟨A,a,_s1,_list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,_s3,_list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨D,u,_s4,_list4,_hD,hu,reverseC,fifth,_tail4⟩ := overflow_uncons tail3
  have first := growing_source_balance 1 3 1 A a b
    (by decide) (by decide) (by decide) hA ha hb outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have next := growing_source_balance 3 2 a B b c
    (by decide) (by decide) ha hB hb hc reverseA third reverseB
  rw [first.2,next.2,next.1] at fourth
  simp only [SevenColumn.lowDigit] at fourth
  have bOne : b=1 := by omega
  have cZero : c=0 := by omega
  have valueC : C=9 := by omega
  rw [valueC,cZero] at reverseC
  simp only [SevenColumn.carry] at reverseC
  have uZero : u=0 := by omega
  rw [valueC,uZero] at fifth
  simp only [SevenColumn.lowDigit] at fifth
  omega

theorem actual_one_four_five_one_fifth_ge_nine
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,4,5,1]) :
    9≤columnSum d W 4 := by
  have first : columnSum d W 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second : columnSum d W 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have fourth : columnSum d W 3=1 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have currentAd := canonical_admissible _ _ _ can
  have notFive : W≠5 := by
    intro five
    have reflection := currentAd.2.2.2.1 1 (by omega)
    rw [show W-1-1=3 by omega,second,fourth] at reflection
    omega
  have currentRoom : 6≤W := by omega
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,width,maps,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sourceWidth : K+1=W := by simpa [nextWidth,mode] using width
  have ad := canonical_admissible _ _ _ canE
  have full := congrArg (fun xs : List Nat => xs++[columnSum d W 4]) word
  change wordPrefix (columnSum d W) 5=[1,4,5,1,columnSum d W 4] at full
  have image : wordPrefix (nextColumns (columnSum e K) K) 5=
      [1,4,5,1,columnSum d W 4] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4]=_
    rw [maps 0 (by omega),maps 1 (by omega),maps 2 (by omega),
      maps 3 (by omega),maps 4 (by omega)]
    exact full
  have four := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns (columnSum e K) K) 4=[1,4,5,1] at four
  have head := (growing_four_frame 1 4 5 1
    (by decide) (by decide) (columnSum e K) K ad (by omega) mode four).1
  have tail := actual_overflowTail (columnSum e K) K 1 4 ad
    (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 4)
    (segment (columnSum e K) 1 4) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
  have rest := congrArg List.tail image
  change segment (nextColumns (columnSum e K) K) 1 4=
    [4,5,1,columnSum d W 4] at rest
  rw [rest,head] at tail
  exact one_four_five_one_growing_fifth_lower (columnSum d W 4) _ tail

private theorem inverse_two_eight_ten_two
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (zero : DecimalDigits.carry q K=0)
    (image : wordPrefix (nextColumns q K) 4=[2,8,10,2]) :
    wordPrefix q 4=[1,4,5,1] ∧
    DecimalDigits.carry q 4=0 ∧
    DecimalDigits.carry q (K-4)=0 := by
  have y0 : nextColumns q K 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have cell0 := nineTwelveCell[ng_cell] q K 0 0 0 2
    ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨value0,far1,low1⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell0
      (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at value0
  change DecimalDigits.carry q 1=0 at low1
  change DecimalDigits.carry q (K-1)=0 at far1
  have y1 : nextColumns q K 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have cell1 := nineTwelveCell[ng_cell] q K 1 0 0 8
    ad (by omega) zero low1
    far1 y1
  obtain ⟨value1,far2,low2⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell1
      (by decide) (by decide) (by decide) (by decide)
  change q 1=4 at value1
  change DecimalDigits.carry q 2=0 at low2
  change DecimalDigits.carry q (K-2)=0 at far2
  have y2 : nextColumns q K 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell2 := nineTwelveCell[ng_cell] q K 2 0 0 10
    ad (by omega) zero low2
    far2 y2
  obtain ⟨value2,far3,low3⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change q 2=5 at value2
  change DecimalDigits.carry q 3=0 at low3
  change DecimalDigits.carry q (K-3)=0 at far3
  have y3 : nextColumns q K 3=2 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell3 := nineTwelveCell[ng_cell] q K 3 0 0 2
    ad (by omega) zero low3
    far3 y3
  obtain ⟨value3,far4,low4⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
  change q 3=1 at value3
  change DecimalDigits.carry q 4=0 at low4
  change DecimalDigits.carry q (K-4)=0 at far4
  refine ⟨?_,low4,far4⟩
  rw [prefix_four,value0,value1,value2,value3]

private theorem inverse_four_seventeen_zero_six
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (zero : DecimalDigits.carry q K=0)
    (image : wordPrefix (nextColumns q K) 4=[4,17,0,6]) :
    wordPrefix q 4=[2,8,10,2] ∧
    DecimalDigits.carry q 4=0 ∧
    DecimalDigits.carry q (K-4)=1 := by
  have y0 : nextColumns q K 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have cell0 := nineTwelveCell[ng_cell] q K 0 0 0 4
    ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨value0,far1,low1⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell0
      (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at value0
  change DecimalDigits.carry q 1=0 at low1
  change DecimalDigits.carry q (K-1)=0 at far1
  have y1 : nextColumns q K 1=17 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have cell1 := nineTwelveCell[ng_cell] q K 1 0 0 17
    ad (by omega) zero low1
    far1 y1
  obtain ⟨value1,far2,low2⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell1
      (by decide) (by decide) (by decide) (by decide)
  change q 1=8 at value1
  change DecimalDigits.carry q 2=0 at low2
  change DecimalDigits.carry q (K-2)=1 at far2
  have y2 : nextColumns q K 2=0 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell2 := nineTwelveCell[ng_cell] q K 2 0 1 0
    ad (by omega) zero low2
    far2 y2
  obtain ⟨value2,low3,far3⟩ :=
    nineTwelveCell[ng_zero_one_zero] _ _ _ cell2
  change q 2=10 at value2
  change DecimalDigits.carry q 3=1 at low3
  change DecimalDigits.carry q (K-3)=0 at far3
  have y3 : nextColumns q K 3=6 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell3 := nineTwelveCell[ng_cell] q K 3 1 0 6
    ad (by omega) zero low3
    far3 y3
  obtain ⟨value3,far4,low4⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
  change q 3=2 at value3
  change DecimalDigits.carry q 4=0 at low4
  change DecimalDigits.carry q (K-4)=1 at far4
  refine ⟨?_,low4,far4⟩
  rw [prefix_four,value0,value1,value2,value3]

private theorem inverse_nine_fourteen_one_twelve
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (zero : DecimalDigits.carry q K=0)
    (image : wordPrefix (nextColumns q K) 4=[9,14,1,12]) :
    wordPrefix q 4=[4,17,0,6] ∧
    DecimalDigits.carry q 4=0 ∧
    DecimalDigits.carry q (K-4)=0 := by
  have y0 : nextColumns q K 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have cell0 := nineTwelveCell[ng_cell] q K 0 0 0 9
    ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨value0,low1,far1⟩ :=
    nineTwelveCell[ng_zero_zero_nine_bit] _ _ _ 1 (by decide) cell0
  change q 0=4 at value0
  change DecimalDigits.carry q 1=0 at low1
  change DecimalDigits.carry q (K-1)=1 at far1
  have y1 : nextColumns q K 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have cell1 := nineTwelveCell[ng_cell] q K 1 0 1 14
    ad (by omega) zero low1
    far1 y1
  obtain ⟨value1,far2,low2⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell1
      (by decide) (by decide) (by decide) (by decide)
  change q 1=17 at value1
  change DecimalDigits.carry q 2=1 at low2
  change DecimalDigits.carry q (K-2)=0 at far2
  have y2 : nextColumns q K 2=1 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell2 := nineTwelveCell[ng_cell] q K 2 1 0 1
    ad (by omega) zero low2
    far2 y2
  obtain ⟨value2,far3,low3⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change q 2=0 at value2
  change DecimalDigits.carry q 3=0 at low3
  change DecimalDigits.carry q (K-3)=0 at far3
  have y3 : nextColumns q K 3=12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell3 := nineTwelveCell[ng_cell] q K 3 0 0 12
    ad (by omega) zero low3
    far3 y3
  obtain ⟨value3,far4,low4⟩ :=
    nineTwelveCell[ng_old_inverse] _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
  change q 3=6 at value3
  change DecimalDigits.carry q 4=0 at low4
  change DecimalDigits.carry q (K-4)=0 at far4
  refine ⟨?_,low4,far4⟩
  rw [prefix_four,value0,value1,value2,value3]

private theorem ng_fifth_eighteen_of_low_bound
    (x y a b : Nat) (lower : 9≤x)
    (cell : nineTwelveCell[NgCell] x 0 0 y a b) : y=18 := by
  obtain ⟨_bound,lowBit,farBit,low,reverse,balance⟩ := cell
  omega

private theorem ng_fifth_lower_of_source_eighteen
    (x y a b : Nat) (value : x=18)
    (cell : nineTwelveCell[NgCell] x 0 1 y a b) : 16≤y := by
  obtain ⟨_bound,lowBit,farBit,low,reverse,balance⟩ := cell
  omega

private theorem ng_high_zero_contradiction
    (x y a b : Nat) (lower : 10≤x)
    (cell : nineTwelveCell[NgCell] x 0 0 y a b) : False := by
  obtain ⟨_bound,_lowBit,_farBit,_low,reverse,_balance⟩ := cell
  omega

theorem actual_two_eight_ten_two_fifth_eq_eighteen
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[2,8,10,2]) :
    columnSum d W 4=18 := by
  obtain ⟨e,K,canE,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t W 2 8 10 2 d room can word
      (fun q K ad roomK image =>
        short_forward_nongrowing 2 [8,10,2] (by decide) (by decide)
          (fun s tail => by
            have bound := nineTwelveBound[growing_two_eight_ten_fourth_lower] 2 s tail
            omega)
          q K ad (by change 4≤K; exact roomK) image)
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have image := (image_four q K W d (by omega) maps).trans word
  obtain ⟨prefEq,low4,far4⟩ :=
    inverse_two_eight_ten_two q K ad (by omega) zero image
  have lower := actual_one_four_five_one_fifth_ge_nine
    (t-1) K e (by omega) canE prefEq
  change 9≤q 4 at lower
  have cell := nineTwelveCell[ng_cell] q K 4 0 0 (columnSum d W 4)
    ad (by omega) zero low4 far4 (maps 4 (by omega))
  exact ng_fifth_eighteen_of_low_bound _ _ _ _ lower cell

theorem actual_four_seventeen_zero_six_fifth_ge_sixteen
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[4,17,0,6]) :
    16≤columnSum d W 4 := by
  obtain ⟨e,K,canE,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t W 4 17 0 6 d room can word
      (fun q K ad roomK image =>
        short_forward_nongrowing 4 [17,0,6] (by decide) (by decide)
          (nineTwelveRZero[four_seventeen_growing_impossible] 0 6)
          q K ad (by change 4≤K; exact roomK) image)
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have image := (image_four q K W d (by omega) maps).trans word
  obtain ⟨prefEq,low4,far4⟩ :=
    inverse_four_seventeen_zero_six q K ad (by omega) zero image
  have fifth := actual_two_eight_ten_two_fifth_eq_eighteen
    (t-1) K e (by omega) canE prefEq
  change q 4=18 at fifth
  have cell := nineTwelveCell[ng_cell] q K 4 0 1 (columnSum d W 4)
    ad (by omega) zero low4 far4 (maps 4 (by omega))
  exact ng_fifth_lower_of_source_eighteen _ _ _ _ fifth cell

theorem actual_nine_fourteen_one_twelve_impossible
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[9,14,1,12]) : False := by
  have head := first_three_of_four (columnSum d W) 9 14 1 12 word
  have room := nineTwelveCell[actual_room_five_of_three]
    t W 9 14 1 d can head (by decide) (by decide)
  obtain ⟨e,K,canE,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t W 9 14 1 12 d room can word
      (fun q K ad roomK image =>
        short_forward_nongrowing 9 [14,1,12] (by decide) (by decide)
          (nineTwelveRZero[nine_fourteen_one_growing_impossible] 12)
          q K ad (by change 4≤K; exact roomK) image)
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have image := (image_four q K W d (by omega) maps).trans word
  obtain ⟨prefEq,low4,far4⟩ :=
    inverse_nine_fourteen_one_twelve q K ad (by omega) zero image
  have lower := actual_four_seventeen_zero_six_fifth_ge_sixteen
    (t-1) K e (by omega) canE prefEq
  change 16≤q 4 at lower
  have cell := nineTwelveCell[ng_cell] q K 4 0 0 (columnSum d W 4)
    ad (by omega) zero low4 far4 (maps 4 (by omega))
  exact ng_high_zero_contradiction _ _ _ _ (by omega) cell

theorem actual_nine_fourteen_selected_fourth_high_third
    (t W a b : Nat) (d : Nat → Nat) (ha : a<2) (hb : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[9,14,1+9*a,3+9*b]) :
    a=1 := by
  rcases (show a=0 ∨ a=1 by omega) with aZero | aOne
  · have lowWord : wordPrefix (columnSum d W) 4=[9,14,1,3+9*b] := by
      simpa only [aZero,Nat.mul_zero,Nat.add_zero] using word
    rcases (show b=0 ∨ b=1 by omega) with bZero | bOne
    · have head := first_three_of_four (columnSum d W) 9 14 1 (3+9*b) lowWord
      have lower :=
        Direct196Overflow.BNineFourteenOneFourthBound.actual_nine_fourteen_one_fourth_ge_ten
          t W d can head
      have fourth : columnSum d W 3=3+9*b :=
        congrArg (fun xs : List Nat => xs.getD 3 0) lowWord
      omega
    · rw [bOne] at lowWord
      exact False.elim (actual_nine_fourteen_one_twelve_impossible t W d can lowWord)
  · exact aOne

end P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion

#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_one_four_five_one_fifth_ge_nine
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_two_eight_ten_two_fifth_eq_eighteen
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_four_seventeen_zero_six_fifth_ge_sixteen
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_nine_fourteen_one_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_nine_fourteen_selected_fourth_high_third
