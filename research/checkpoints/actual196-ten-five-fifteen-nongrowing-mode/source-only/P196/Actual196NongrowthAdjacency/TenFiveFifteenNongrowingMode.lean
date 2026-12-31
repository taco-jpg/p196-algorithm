import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenFourSixTenNineEighteenExclusion

/-! SOURCE_ONLY_UNCOMPILED.
C01 mode restriction: actual [10,5,15] has only a nongrowing predecessor.
The growing alternative forces the SAME actual [9,15,18] predecessor.
That row has only a nongrowing [4,17,18] predecessor, which is impossible.
The existing saturated-eighteen scalar lemma is reused from the standalone
b0 source; its native qualification remains a prerequisite. No inverse table,
orbit evaluation, accepted-provider reproof, or P196 closure is claimed. -/
namespace P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "c01NeutralPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFourSixTenNineEighteenExclusion
  let declaration := supplier ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem four_seventeen_growing_dead
    (s : List Nat) (tail : OverflowTail [17,18] s 13 1 1) : False := by
  obtain ⟨A,z,_rest,_list,_hA,hz,reverse,emission,_tail⟩ := overflow_uncons tail
  have bounds := growing_output_bounds 4 1 17 A z
    (by decide) hz reverse emission
  omega

private theorem four_seventeen_nongrowing_dead
    (s : List Nat) (no : NoOverflow [4,17,18] s 0 0) : False := by
  obtain ⟨A,z,_s1,_list1,hA,hz,reverseA,first,tail1⟩ := nongrowing_uncons no
  obtain ⟨_valueA,upperA,lowerA⟩ := nongrowing_inverse_unique 4 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz reverseA first
  change z=0 at upperA
  change SevenColumn.carry A 0=0 at lowerA
  rw [lowerA,upperA] at tail1
  obtain ⟨B,u,_s2,_list2,hB,hu,reverseB,second,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_valueB,upperB,lowerB⟩ := nongrowing_inverse_unique 17 B 0 0 u
    (by decide) (by decide) (by decide) hB (by decide) hu reverseB second
  change u=1 at upperB
  change SevenColumn.carry B 0=0 at lowerB
  rw [lowerB,upperB] at tail2
  obtain ⟨C,v,_s3,_list3,hC,hv,reverseC,third,_tail3⟩ := nongrowing_uncons tail2
  exact c01NeutralPrivate[eighteen_low_zero_high_one_impossible]
    C v hC hv reverseC third

theorem supplied_four_seventeen_eighteen_impossible
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (word : wordPrefix (nextColumns q K) 3=[4,17,18]) : False := by
  have mode := short_forward_nongrowing 4 [17,18] (by decide) (by decide)
    four_seventeen_growing_dead q K ad room word
  exact four_seventeen_nongrowing_dead _
    (nongrowing_prefix q K 3 [4,17,18] ad room mode word)

private theorem unequal_three_wide
    (q : Nat → Nat) (W a b c : Nat) (ad : Admissible W q)
    (room : 3≤W) (word : wordPrefix q 3=[a,b,c]) (different : a≠c) :
    4≤W := by
  have head := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  change q 0=a at head
  change q 2=c at third
  by_contra small
  have width : W=3 := by omega
  have symmetric := ad.2.2.2.1 0 (by omega)
  rw [show W-1-0=2 by omega,head,third] at symmetric
  omega

theorem actual_four_seventeen_eighteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[4,17,18]) : False := by
  have wide := unequal_three_wide (columnSum d W) W 4 17 18
    (canonical_admissible _ _ _ can) room word (by decide)
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d wide can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 3≤K := by omega
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_three
    (columnSum e K) K W d room columns).trans word
  exact supplied_four_seventeen_eighteen_impossible
    (columnSum e K) K (canonical_admissible _ _ _ ce) sourceRoom image

private theorem nine_fifteen_growing_dead
    (s : List Nat) (tail : OverflowTail [15,18] s 18 1 1) : False := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,_hB,hu,reverseA,third,_tail2⟩ := overflow_uncons tail1
  obtain ⟨valueA,lowerA⟩ := growing_source_balance 9 6 1 A z u
    (by decide) (by decide) (by decide) hA hz hu outer second reverseA
  rw [lowerA,valueA] at third
  have digitBound : lowDigit B z<10 := Nat.mod_lt _ (by decide)
  have delayBound : lowDigit (6+9*z) u≤7 := by
    simp only [SevenColumn.lowDigit]
    rcases (show z=0 ∨ z=1 by omega) with zero | one <;> omega
  omega

private theorem nine_fifteen_nongrowing_source
    (s : List Nat) (no : NoOverflow [9,15,18] s 0 0) :
    s=[4,17,18] := by
  obtain ⟨A,z,s1,list1,hA,hz,reverseA,first,tail1⟩ := nongrowing_uncons no
  obtain ⟨valueA,upperA,lowerA⟩ := nine_zero_ports A z hA hz reverseA first
  rw [lowerA,upperA] at tail1
  obtain ⟨B,u,s2,list2,hB,hu,reverseB,second,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨valueB,upperB,lowerB⟩ := nongrowing_inverse_unique 15 B 0 1 u
    (by decide) (by decide) (by decide) hB (by decide) hu reverseB second
  change B=17 at valueB
  change u=1 at upperB
  change SevenColumn.carry B 0=1 at lowerB
  rw [lowerB,upperB] at tail2
  obtain ⟨C,v,s3,list3,hC,hv,reverseC,third,tail3⟩ := nongrowing_uncons tail2
  have valueC : C=18 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseC third
    omega
  cases tail3
  rw [list1,list2,list3,valueA,valueB,valueC]

theorem actual_nine_fifteen_eighteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[9,15,18]) : False := by
  have wide := unequal_three_wide (columnSum d W) W 9 15 18
    (canonical_admissible _ _ _ can) room word (by decide)
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d wide can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have ad := canonical_admissible _ _ _ ce
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 3≤K := by omega
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_three
    (columnSum e K) K W d room columns).trans word
  have mode := short_forward_nongrowing 9 [15,18] (by decide) (by decide)
    nine_fifteen_growing_dead (columnSum e K) K ad sourceRoom image
  have source := nine_fifteen_nongrowing_source _
    (nongrowing_prefix (columnSum e K) K 3 [9,15,18] ad sourceRoom mode image)
  exact actual_four_seventeen_eighteen_impossible (t-1) K e sourceRoom ce source

private theorem ten_five_fifteen_growing_tail
    (s : List Nat) (tail : OverflowTail [5,15] s 9 0 1) :
    s=[15,18] := by
  obtain ⟨A,z,s1,list1,hA,hz,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,u,s2,list2,hB,hu,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨v,hv,reverseB⟩ := tail2.outer_carry
  have zOne : z=1 := by
    simp only [SevenColumn.carry] at outer
    omega
  have valueA : A=15 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseA second
    omega
  rw [valueA,zOne] at reverseA
  rw [valueA] at third
  change 15=lowDigit B 1+lowDigit 15 u at third
  have uOne : u=1 := by
    have digitBound : lowDigit B 1<10 := Nat.mod_lt _ (by decide)
    simp only [SevenColumn.lowDigit] at third
    omega
  have valueB : B=18 := by
    rw [uOne] at third reverseB
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at third reverseB
    omega
  cases tail2
  rw [list1,list2,valueA,valueB]

private theorem ten_five_fifteen_growing_source
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (one : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 3=[10,5,15]) :
    wordPrefix q 3=[9,15,18] := by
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
  have tail := actual_overflowTail q K 1 2 ad (by decide) (by omega) one
  rw [Nat.sub_self,show K-1+1=K by omega,one] at tail
  change OverflowTail (segment (nextColumns q K) 1 2) (segment q 1 2)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at tail
  have rest := congrArg List.tail word
  change segment (nextColumns q K) 1 2=[5,15] at rest
  rw [rest,headValue] at tail
  change OverflowTail [5,15] (segment q 1 2) 9 0 1 at tail
  have selected := ten_five_fifteen_growing_tail _ tail
  have second := congrArg (fun xs : List Nat => xs.getD 0 0) selected
  have third := congrArg (fun xs : List Nat => xs.getD 1 0) selected
  change q 1=15 at second
  change q 2=18 at third
  change [q 0,q 1,q 2]=[9,15,18]
  rw [headValue,second,third]

private theorem ten_five_fifteen_nongrowing_source
    (s : List Nat) (no : NoOverflow [10,5,15] s 0 0) :
    s=[5,2,17] := by
  have candidate : NoOverflow [10,5,15] [5,2,17] 0 0 :=
    .cons (z:=0) (by decide) (by decide) (by decide) (by decide)
      (.cons (z:=1) (by decide) (by decide) (by decide) (by decide)
        (.cons (z:=1) (by decide) (by decide) (by decide) (by decide) (.nil _ _)))
  have interior : ∀ v, v∈[10,5,15] → 1≤v ∧ v≤17 ∧ v≠9 := by
    intro v member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  exact interior_nongrowing_unique [10,5,15] s [5,2,17] 0 0 interior
    (by decide) (by decide) no candidate

theorem actual_ten_five_fifteen_nongrowing_predecessor
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[10,5,15]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      wordPrefix (columnSum e K) 3=[5,2,17] ∧
      NoOverflow [10,5,15] (wordPrefix (columnSum e K) 3) 0 0 := by
  have wide := unequal_three_wide (columnSum d W) W 10 5 15
    (canonical_admissible _ _ _ can) room word (by decide)
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d wide can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have ad := canonical_admissible _ _ _ ce
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 3≤K := by omega
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_three
    (columnSum e K) K W d room columns).trans word
  have mode : DecimalDigits.carry (columnSum e K) K=0 := by
    by_contra notZero
    have bit := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 K (by omega)
    have one : DecimalDigits.carry (columnSum e K) K=1 := by omega
    have source := ten_five_fifteen_growing_source
      (columnSum e K) K ad sourceRoom one image
    exact actual_nine_fifteen_eighteen_impossible (t-1) K e sourceRoom ce source
  have sameWidth : K=W := by
    simpa only [nextWidth,mode,if_pos rfl] using width
  have no := nongrowing_prefix (columnSum e K) K 3 [10,5,15] ad sourceRoom mode image
  exact ⟨e,K,⟨ce,width,columns,mode⟩,sameWidth,
    ten_five_fifteen_nongrowing_source _ no,no⟩

#print axioms supplied_four_seventeen_eighteen_impossible
#print axioms actual_four_seventeen_eighteen_impossible
#print axioms actual_nine_fifteen_eighteen_impossible
#print axioms actual_ten_five_fifteen_nongrowing_predecessor
end P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode
