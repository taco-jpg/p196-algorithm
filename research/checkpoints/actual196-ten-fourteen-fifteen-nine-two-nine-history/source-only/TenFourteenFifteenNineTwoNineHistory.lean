import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.C01FinalRowLocal
import P196.Actual196TwoFourteenOuterOneZeroTenThreeSixteenHistory
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyHighFirstRestriction
import P196.Actual196NongrowthAdjacency.FiveSevenSevenGrowingPredecessor
import P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds

/-! SOURCE_ONLY_UNCOMPILED.
The actual [10,14,15,9,2,9] incoming branch retains its one chosen
predecessor and its complete original map. Existing scalar inverse
theorems and both original nine-port classifications are reused.
The two excluded words consume the separate SAME577 growing-mode
and growing-bound suppliers, whose native qualification is pending. -/
namespace P196.Actual196NongrowthAdjacency.TenFourteenFifteenNineTwoNineHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.FiveSevenSevenGrowingPredecessor
open P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "incomingC01[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.C01FinalRowLocal
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem image_six
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 6≤W)
    (columns : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d W) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
    columnSum d W 3,columnSum d W 4,columnSum d W 5]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]

theorem nongrowing_ten_fourteen_fifteen_nine_two_nine_sources
    (s : List Nat) (history : NoOverflow [10,14,15,9,2,9] s 0 0) :
    s=[5,7,7,9,11,4] ∨ s=[5,7,7,9,11,9] ∨ s=[5,7,7,14,10,14] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons history
  obtain ⟨eq0,port0,low0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  change a0=5 at eq0
  change z0=0 at port0
  rw [low0,port0] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨eq1,port1,low1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  change a1=7 at eq1
  change z1=0 at port1
  rw [low1,port1] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨eq2,port2,low2⟩ := nongrowing_inverse_unique 15 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  change a2=7 at eq2
  change z2=1 at port2
  rw [low2,port2] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases incomingC01[nine_zero_one_ports] a3 z3 ha3 hz3 hy3 hv3 with
    ⟨eq3,port3,low3⟩ | ⟨eq3,port3,low3⟩
  · rw [low3,port3] at tail3
    obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨eq4,port4,low4⟩ := nongrowing_inverse_unique 2 a4 0 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    change a4=11 at eq4
    change z4=0 at port4
    rw [low4,port4] at tail4
    obtain ⟨a5,z5,s6,hs5,_ha5,hz5,hy5,hv5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨e,eBit,eq5,_port5,_low5⟩ :=
      Actual196TwoFourteenOuterOneZero.nine_low_one_high_zero_sources
        a5 z5 hz5 hy5 hv5
    have empty : s6=[] := by cases tail5; rfl
    have alternatives : e=0 ∨ e=1 := by omega
    rcases alternatives with zero | one
    · left
      have chosen : a5=4 := by simpa only [zero,Nat.mul_zero,Nat.add_zero] using eq5
      simp only [hs0,hs1,hs2,hs3,hs4,hs5,empty,eq0,eq1,eq2,eq3,eq4,chosen]
    · right
      left
      have chosen : a5=9 := by simpa only [one] using eq5
      simp only [hs0,hs1,hs2,hs3,hs4,hs5,empty,eq0,eq1,eq2,eq3,eq4,chosen]
  · rw [low3,port3] at tail3
    obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨eq4,port4,low4⟩ := nongrowing_inverse_unique 2 a4 1 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    change a4=10 at eq4
    change z4=1 at port4
    rw [low4,port4] at tail4
    obtain ⟨a5,z5,s6,hs5,ha5,hz5,hy5,hv5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨eq5,_port5,_low5⟩ :=
      incomingC01[nine_one_one_ports] a5 z5 ha5 hz5 hy5 hv5
    have empty : s6=[] := by cases tail5; rfl
    right
    right
    simp only [hs0,hs1,hs2,hs3,hs4,hs5,empty,eq0,eq1,eq2,eq3,eq4,eq5]

theorem actual_five_seven_seven_nine_eleven_four_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,7,9,11,4]) : False := by
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have first : columnSum d W 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have sixth : columnSum d W 5=4 := congrArg (fun xs : List Nat => xs.getD 5 0) word
    have reflected := DecimalDigits.columnSum_symmetric d W 0 (by omega)
    rw [show W-1-0=5 by omega,first,sixth] at reflected
    omega
  have short := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (columnSum d W) 3=[5,7,7] at short
  obtain ⟨_positive,_wide,e,K,canE,widthE,_roomE,_width,map,mode,_head,_tail⟩ :=
    actual_five_seven_seven_growing_predecessor t W d (by omega) can short
  have image := (image_six (columnSum e K) K W d room map).trans word
  have bound := growing_five_seven_seven_nine_eleven_sixth_lower
    (columnSum e K) K 4 (canonical_admissible _ _ _ canE) (by omega) mode image
  omega

theorem actual_five_seven_seven_fourteen_ten_fourteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,7,14,10,14]) : False := by
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have first : columnSum d W 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have sixth : columnSum d W 5=14 := congrArg (fun xs : List Nat => xs.getD 5 0) word
    have reflected := DecimalDigits.columnSum_symmetric d W 0 (by omega)
    rw [show W-1-0=5 by omega,first,sixth] at reflected
    omega
  have short := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (columnSum d W) 3=[5,7,7] at short
  obtain ⟨_positive,_wide,e,K,canE,widthE,_roomE,_width,map,mode,_head,_tail⟩ :=
    actual_five_seven_seven_growing_predecessor t W d (by omega) can short
  have image := (image_six (columnSum e K) K W d room map).trans word
  have bound := growing_five_seven_seven_fourteen_ten_sixth_upper
    (columnSum e K) K 14 (canonical_admissible _ _ _ canE) (by omega) mode image
  omega

def NongrowingHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ 0<t ∧ 7≤W ∧
  wordPrefix (columnSum d W) 6=[10,14,15,9,2,9] ∧
  ∃ e : Nat → Nat,
    Canonical (orbit 196 (t-1)) e W ∧
    Admissible W (columnSum e W) ∧
    DecimalDigits.carry (columnSum e W) W=0 ∧
    nextWidth (columnSum e W) W=W ∧
    (∀ i, i<W → nextColumns (columnSum e W) W i=columnSum d W i) ∧
    NoOverflow [10,14,15,9,2,9] (wordPrefix (columnSum e W) 6) 0 0 ∧
    wordPrefix (columnSum e W) 6=[5,7,7,9,11,9]

theorem actual_ten_fourteen_fifteen_nine_two_nine_history
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,15,9,2,9]) :
    NongrowingHistory t W d := by
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have first : columnSum d W 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have sixth : columnSum d W 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) word
    have reflected := DecimalDigits.columnSum_symmetric d W 0 (by omega)
    rw [show W-1-0=5 by omega,first,sixth] at reflected
    omega
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,width,map⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at width
  have widthBound : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image : wordPrefix (nextColumns q K) 6=[10,14,15,9,2,9] :=
    (image_six q K W d room map).trans word
  have firstFour := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns q K) 4=[10,14,15,9] at firstFour
  have mode := Actual196TwoFourteenOuterOneZero.five_family_ten_large_second_nongrowing
    14 15 9 (by decide) q K ad (by omega) firstFour
  have sameWidth : K=W := by simpa only [nextWidth,if_pos mode] using width
  have raw := nongrowing_prefix q K 6 [10,14,15,9,2,9] ad (by omega) mode image
  have selected : wordPrefix q 6=[5,7,7,9,11,9] := by
    rcases nongrowing_ten_fourteen_fifteen_nine_two_nine_sources _ raw with
      first | middle | last
    · exact False.elim
        (actual_five_seven_seven_nine_eleven_four_impossible
          (t-1) K e (by omega) canE first)
    · exact middle
    · exact False.elim
        (actual_five_seven_seven_fourteen_ten_fourteen_impossible
          (t-1) K e (by omega) canE last)
  change Admissible K (columnSum e K) at ad
  change DecimalDigits.carry (columnSum e K) K=0 at mode
  change nextWidth (columnSum e K) K=W at width
  change NoOverflow [10,14,15,9,2,9] (wordPrefix (columnSum e K) 6) 0 0 at raw
  change wordPrefix (columnSum e K) 6=[5,7,7,9,11,9] at selected
  subst K
  exact ⟨can,room,positive,wide,word,e,canE,ad,mode,width,map,raw,selected⟩

#print axioms nongrowing_ten_fourteen_fifteen_nine_two_nine_sources
#print axioms actual_five_seven_seven_nine_eleven_four_impossible
#print axioms actual_five_seven_seven_fourteen_ten_fourteen_impossible
#print axioms actual_ten_fourteen_fifteen_nine_two_nine_history
end P196.Actual196NongrowthAdjacency.TenFourteenFifteenNineTwoNineHistory
