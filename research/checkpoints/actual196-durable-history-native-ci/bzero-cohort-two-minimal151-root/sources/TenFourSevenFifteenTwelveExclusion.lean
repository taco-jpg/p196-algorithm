import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
import P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory

/-! SOURCE_ONLY_UNCOMPILED.
The exact c=u=1 subcase of the retained [10,4,7,6+9c,3+9u,3+9v]
source is excluded. The full original SelectedGrowingHistory is kept first;
the supplied refiner uses its SAME e/K and changes only the bit restriction.
The old actual [2,11,1,8,17] obstruction is reused, with no inverse evaluation. -/
namespace P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory
set_option autoImplicit false
set_option Elab.async false

macro "selectedSevenBandCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let ns := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩

macro "selectedSevenTerminalCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let ns := `Actual196BandP1TerminalHistories
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩

macro "selectedSevenCapCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem ten_four_seven_growing_fourth_bound (T : Nat) (s : List Nat)
    (tail : OverflowTail [4,7,T] s 9 0 1) : T≤12 := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,hB,hu,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,v,_s3,_list3,_hC,hv,reverseB,fourth,_tail3⟩ := overflow_uncons tail2
  have zOne : z=1 := by
    simp only [SevenColumn.carry] at outer
    omega
  have aFourteen : A=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseA second
    omega
  rw [aFourteen,zOne] at reverseA
  rw [aFourteen] at third fourth
  change 7=lowDigit B 1+lowDigit 14 u at third
  change T=lowDigit C (SevenColumn.carry B 1)+lowDigit B v at fourth
  have balance := growing_source_balance 5 2 1 B u v
    (by decide) (by decide) (by decide) hB hu hv reverseA third reverseB
  rw [balance.1] at reverseB
  rw [balance.2,balance.1] at fourth
  exact (growing_output_bounds 2 u T C v hu hv reverseB fourth).2

private theorem ten_four_seven_fifteen_mode
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (word : wordPrefix (nextColumns q K) 4=[10,4,7,15]) :
    DecimalDigits.carry q K=0 := by
  by_cases zero : DecimalDigits.carry q K=0
  · exact zero
  · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (by omega)
    have one : DecimalDigits.carry q K=1 := by omega
    have tail := (selectedSevenBandCore[ten_head_growing_four_frame]
      4 7 15 q K ad room one word).2
    have bound := ten_four_seven_growing_fourth_bound 15 _ tail
    omega

private theorem image_five
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 5≤W)
    (columns : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d W) 5 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega)]

private theorem ten_four_seven_fifteen_twelve_source
    (s : List Nat) (no : NoOverflow [10,4,7,15,12] s 0 0) :
    s=[5,2,3,17,15] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=2 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 7 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=3 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 15 A3 0 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=17 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    nongrowing_uncons tail4
  have value4 := (nongrowing_inverse_unique 12 A4 1 1 z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4).1
  change A4=15 at value4
  cases tail5
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem five_two_three_seventeen_fifteen_source
    (s : List Nat) (no : NoOverflow [5,2,3,17,15] s 0 0) :
    s=[2,11,1,8,17] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=2 at value0
  change z0=1 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 2 A1 0 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=11 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=1 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 3 A2 1 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=1 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 1=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 17 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=8 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    nongrowing_uncons tail4
  have value4 := (nongrowing_inverse_unique 15 A4 0 1 z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4).1
  change A4=17 at value4
  cases tail5
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

theorem actual_ten_four_seven_fifteen_twelve_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,7,15,12]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[10,4,7,15] at four
  obtain ⟨e,K,ce,sameK,_widthE,columnsE,modeE,_noFourE⟩ :=
    actual_nongrowing_four_relation t W 10 4 7 15 d room can four
      ten_four_seven_fifteen_mode
  have imageE := (image_five (columnSum e K) K W d room columnsE).trans word
  have noE := nongrowing_prefix (columnSum e K) K 5 [10,4,7,15,12]
    (canonical_admissible _ _ _ ce) (by omega) modeE imageE
  have sourceE := ten_four_seven_fifteen_twelve_source _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,3,17] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 3 17 e (by omega) ce fourE
      (selectedSevenTerminalCore[five_two_forward_nongrowing] 3 17)
  have imageF := (image_five (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := nongrowing_prefix (columnSum f J) J 5 [5,2,3,17,15]
    (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := five_two_three_seventeen_fifteen_source _ noF
  exact selectedSevenCapCore[actual_two_eleven_one_eight_seventeen_impossible]
    ((t-1)-1) J f (by omega) cf sourceF

/-- The complete old parent first, followed by its SAME selected witness and new cut. -/
def RestrictedGrowingHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  SelectedGrowingHistory t W d ∧
    ∃ e K c u v n,
      10≤K ∧ K+1=W ∧ c<2 ∧ u<2 ∧ v<2 ∧ n<2 ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 6=[10,4,7,6+9*c,3+9*u,3+9*v] ∧
      wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,1,0,0,c,u,v] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 6=
        [1,0,0,c,u,v] ∧
      n=DecimalDigits.carry (columnSum e K) (K-6) ∧
      (c=0 ∨ u=0)

theorem refine_supplied_growing_history
    (t W : Nat) (d : Nat → Nat) (history : SelectedGrowingHistory t W d) :
    RestrictedGrowingHistory t W d := by
  rcases history with ⟨can,room,wide,word,positive,e,K,c,u,v,n,
    roomK,sameWidth,hc,hu,hv,hn,ce,width,columns,mode,source,low,high,inner⟩
  have selection : c=0 ∨ u=0 := by
    by_cases cZero : c=0
    · exact Or.inl cZero
    · by_cases uZero : u=0
      · exact Or.inr uZero
      · have cOne : c=1 := by omega
        have uOne : u=1 := by omega
        have five := congrArg (fun xs : List Nat => xs.take 5) source
        change wordPrefix (columnSum e K) 5=[10,4,7,6+9*c,3+9*u] at five
        rw [cOne,uOne] at five
        change wordPrefix (columnSum e K) 5=[10,4,7,15,12] at five
        exact False.elim (actual_ten_four_seven_fifteen_twelve_impossible
          (t-1) K e (by omega) ce five)
  refine ⟨⟨can,room,wide,word,positive,e,K,c,u,v,n,
      roomK,sameWidth,hc,hu,hv,hn,ce,width,columns,mode,source,low,high,inner⟩,
    e,K,c,u,v,n,roomK,sameWidth,hc,hu,hv,hn,ce,width,columns,mode,
    source,low,high,inner,selection⟩

theorem restricted_growing_history_forget
    (t W : Nat) (d : Nat → Nat) (history : RestrictedGrowingHistory t W d) :
    SelectedGrowingHistory t W d := by
  exact history.1

#print axioms actual_ten_four_seven_fifteen_twelve_impossible
#print axioms refine_supplied_growing_history
#print axioms restricted_growing_history_forget
end P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion
