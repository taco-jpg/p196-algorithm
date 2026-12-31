import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenZeroExclusion

/-! Source-only actual high-third ninth-output exclusion.
The accepted Native117 actual factories, the original two-eleven actual
predecessor, and all original inverse/balance theorems are reused.
The existing local proof structure is attributed below. The new results
extend its fifth-column words and generalize the fourteen fifth bound.
-/
namespace P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "c01NineZero[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenZeroExclusion
  let space := `P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenZeroExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "c01NineBand[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneBandPZeroRestriction
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "c01NineTerminal[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let space := `Actual196BandP1TerminalHistories
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem first_nine_source
    (s : List Nat) (no : NoOverflow [10,4,15,17,9] s 0 0) :
    s=[5,2,7,18,14] := by
  obtain ⟨A0,z0,_s0,list0,bound0,bit0,reverse0,emission0,tail0⟩ :=
    nongrowing_uncons no
  obtain ⟨raw0,rawPort0,low0⟩ := nongrowing_inverse_unique 10 A0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emission0
  have value0 : A0=5 := by simpa using raw0
  have port0 : z0=0 := by simpa using rawPort0
  rw [low0,port0] at tail0
  obtain ⟨A1,z1,_s1,list1,bound1,bit1,reverse1,emission1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨raw1,rawPort1,low1⟩ := nongrowing_inverse_unique 4 A1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emission1
  have value1 : A1=2 := by simpa using raw1
  have port1 : z1=0 := by simpa using rawPort1
  rw [low1,port1] at tail1
  obtain ⟨A2,z2,_s2,list2,bound2,bit2,reverse2,emission2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨raw2,rawPort2,low2⟩ := nongrowing_inverse_unique 15 A2 0 0 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emission2
  have value2 : A2=7 := by simpa using raw2
  have port2 : z2=1 := by simpa using rawPort2
  rw [low2,port2] at tail2
  obtain ⟨A3,z3,_s3,list3,bound3,bit3,reverse3,emission3,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨raw3,rawPort3,low3⟩ := nongrowing_inverse_unique 17 A3 0 1 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 emission3
  have value3 : A3=18 := by simpa using raw3
  have port3 : z3=1 := by simpa using rawPort3
  rw [low3,port3] at tail3
  obtain ⟨A4,z4,_s4,list4,bound4,bit4,reverse4,emission4,tail4⟩ :=
    nongrowing_uncons tail3
  have forced4 : A4=14 ∧ z4=0 ∧ SevenColumn.carry A4 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverse4 emission4 ⊢
    omega
  obtain ⟨value4,port4,low4⟩ := forced4
  cases tail4
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem second_nine_source
    (s : List Nat) (no : NoOverflow [5,2,7,18,14] s 0 0) :
    s=[2,11,3,9,7] := by
  obtain ⟨A0,z0,_s0,list0,bound0,bit0,reverse0,emission0,tail0⟩ :=
    nongrowing_uncons no
  obtain ⟨raw0,rawPort0,low0⟩ := nongrowing_inverse_unique 5 A0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emission0
  have value0 : A0=2 := by simpa using raw0
  have port0 : z0=1 := by simpa using rawPort0
  rw [low0,port0] at tail0
  obtain ⟨A1,z1,_s1,list1,bound1,bit1,reverse1,emission1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨raw1,rawPort1,low1⟩ := nongrowing_inverse_unique 2 A1 0 1 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emission1
  have value1 : A1=11 := by simpa using raw1
  have port1 : z1=0 := by simpa using rawPort1
  rw [low1,port1] at tail1
  obtain ⟨A2,z2,_s2,list2,bound2,bit2,reverse2,emission2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨raw2,rawPort2,low2⟩ := nongrowing_inverse_unique 7 A2 1 0 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emission2
  have value2 : A2=3 := by simpa using raw2
  have port2 : z2=0 := by simpa using rawPort2
  rw [low2,port2] at tail2
  obtain ⟨A3,z3,_s3,list3,bound3,bit3,reverse3,emission3,tail3⟩ :=
    nongrowing_uncons tail2
  have forced3 : A3=9 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverse3 emission3 ⊢
    omega
  obtain ⟨value3,port3,low3⟩ := forced3
  rw [low3,port3] at tail3
  obtain ⟨A4,z4,_s4,list4,bound4,bit4,reverse4,emission4,tail4⟩ :=
    nongrowing_uncons tail3
  have forced4 : A4=7 ∧ z4=0 ∧ SevenColumn.carry A4 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverse4 emission4 ⊢
    omega
  obtain ⟨value4,port4,low4⟩ := forced4
  cases tail4
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem third_nine_source
    (s : List Nat) (no : NoOverflow [2,11,3,9,7] s 0 0) :
    s=[1,5,11,14,3] := by
  obtain ⟨A0,z0,_s0,list0,bound0,bit0,reverse0,emission0,tail0⟩ :=
    nongrowing_uncons no
  obtain ⟨raw0,rawPort0,low0⟩ := nongrowing_inverse_unique 2 A0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emission0
  have value0 : A0=1 := by simpa using raw0
  have port0 : z0=0 := by simpa using rawPort0
  rw [low0,port0] at tail0
  obtain ⟨A1,z1,_s1,list1,bound1,bit1,reverse1,emission1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨raw1,rawPort1,low1⟩ := nongrowing_inverse_unique 11 A1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emission1
  have value1 : A1=5 := by simpa using raw1
  have port1 : z1=1 := by simpa using rawPort1
  rw [low1,port1] at tail1
  obtain ⟨A2,z2,_s2,list2,bound2,bit2,reverse2,emission2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨raw2,rawPort2,low2⟩ := nongrowing_inverse_unique 3 A2 0 1 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emission2
  have value2 : A2=11 := by simpa using raw2
  have port2 : z2=1 := by simpa using rawPort2
  rw [low2,port2] at tail2
  obtain ⟨A3,z3,_s3,list3,bound3,bit3,reverse3,emission3,tail3⟩ :=
    nongrowing_uncons tail2
  have forced3 : A3=14 ∧ z3=0 ∧ SevenColumn.carry A3 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverse3 emission3 ⊢
    omega
  obtain ⟨value3,port3,low3⟩ := forced3
  rw [low3,port3] at tail3
  obtain ⟨A4,z4,_s4,list4,bound4,bit4,reverse4,emission4,tail4⟩ :=
    nongrowing_uncons tail3
  obtain ⟨raw4,rawPort4,low4⟩ := nongrowing_inverse_unique 7 A4 1 0 z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 emission4
  have value4 : A4=3 := by simpa using raw4
  have port4 : z4=0 := by simpa using rawPort4
  cases tail4
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem fourteen_fifth_lower_scalar
    (V : Nat) (s : List Nat) (tail : OverflowTail [5,11,14,V] s 10 1 1) : 6≤V := by
  obtain ⟨A,a,_s1,_list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,_s3,_list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨D,u,_s4,_list4,_hD,hu,reverseC,fifth,_tail4⟩ := overflow_uncons tail3
  have first := growing_source_balance 1 4 1 A a b
    (by decide) (by decide) (by decide) hA ha hb outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have middle := growing_source_balance 4 7 a B b c
    (by decide) (by decide) ha hB hb hc reverseA third reverseB
  rw [middle.1] at reverseB
  rw [first.2,middle.2,middle.1] at fourth
  have last := growing_source_balance 7 7 b C c u
    (by decide) (by decide) hb hC hc hu reverseB fourth reverseC
  rw [last.1] at reverseC
  rw [first.2,middle.2,last.2,last.1] at fifth
  have bound := (growing_output_bounds 7 c V D u hc hu reverseC fifth).1
  omega

theorem actual_one_five_eleven_fourteen_fifth_lower
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,5,11,14]) :
    6≤columnSum d W 4 := by
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change columnSum d W 0=1 at first
  change columnSum d W 1=5 at second
  change columnSum d W 2=11 at third
  change columnSum d W 3=14 at fourth
  have currentRoom : 6≤W := by
    by_cases five : W=5
    · have reflection := (canonical_admissible _ _ _ can).2.2.2.1 1 (by omega)
      rw [show W-1-1=3 by omega,second,fourth] at reflection
      omega
    · omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sourceWidth : K+1=W := by simpa [nextWidth,mode] using width
  have ad := canonical_admissible _ _ _ ce
  have sourceRoom : 5≤K := by omega
  have image : wordPrefix (nextColumns (columnSum e K) K) 5=
      [1,5,11,14,columnSum d W 4] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),first,second,third,fourth]
  have four := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns (columnSum e K) K) 4=[1,5,11,14] at four
  have head := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 5 11 14 (by decide) (by decide) (columnSum e K) K ad (by omega) mode four).1
  have tail := actual_overflowTail (columnSum e K) K 1 4 ad
    (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 4)
    (segment (columnSum e K) 1 4) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
  have rest := congrArg List.tail image
  change segment (nextColumns (columnSum e K) K) 1 4=
    [5,11,14,columnSum d W 4] at rest
  rw [rest,head] at tail
  change OverflowTail [5,11,14,columnSum d W 4]
    (segment (columnSum e K) 1 4) 10 1 1 at tail
  exact fourteen_fifth_lower_scalar _ _ tail

theorem actual_ten_four_fifteen_seventeen_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,15,17,9]) : False := by
  have forward : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[10,4,15,17] → DecimalDigits.carry q K=0 := by
    intro q K ad sourceRoom image
    exact c01NineBand[band_ten_four_growing_zero] 17 15
      (c01NineBand[band_ten_four_fifteen_growing_impossible] 17)
      q K ad sourceRoom image
  obtain ⟨a,A,stepA,widthA,noA⟩ :=
    c01NineZero[actual_nongrowing_five_step] t W 10 4 15 17 9 d room can word forward
  have wordA := first_nine_source _ noA
  obtain ⟨b,B,stepB,widthB,noB⟩ :=
    c01NineZero[actual_nongrowing_five_step] (t-1) A 5 2 7 18 14 a (by omega) stepA.1 wordA
      (c01NineTerminal[five_two_forward_nongrowing] 7 18)
  have wordB := second_nine_source _ noB
  have fourB := congrArg (fun xs : List Nat => xs.take 4) wordB
  change wordPrefix (columnSum b B) 4=[2,11,3,9] at fourB
  obtain ⟨c,C,canC,widthC,nextC,mapsC,zeroC,_fourC⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) B 3 9 b (by omega) stepB.1 fourB
  have stepC : PreviousColumnRow ((t-1)-1) B b c C 0 :=
    ⟨canC,nextC,mapsC,zeroC⟩
  have imageC := (c01NineZero[image_five] (columnSum c C) C B b (by omega) mapsC).trans wordB
  have noC := nongrowing_prefix (columnSum c C) C 5 [2,11,3,9,7]
    (canonical_admissible _ _ _ canC) (by omega) zeroC imageC
  have wordC := third_nine_source _ noC
  have frontC := congrArg (fun xs : List Nat => xs.take 4) wordC
  change wordPrefix (columnSum c C) 4=[1,5,11,14] at frontC
  have fifthC : columnSum c C 4=3 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) wordC
  have bound := actual_one_five_eleven_fourteen_fifth_lower
    (((t-1)-1)-1) C c (by omega) stepC.1 frontC
  omega

end P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion

#print axioms P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion.actual_one_five_eleven_fourteen_fifth_lower
#print axioms P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion.actual_ten_four_fifteen_seventeen_nine_impossible
