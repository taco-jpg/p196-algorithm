import Lean.PrivateName
import P196.Actual196TwoFourteenOuterLastRows
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFourteenElevenSixBalances
import P196.Direct196Overflow.ANongrowthEntry
import P196.Actual196NongrowthAdjacency.C01FinalRowLocal

/-! SOURCE_ONLY_UNCOMPILED.
The actual neutral row [14,10,9,9,6] retains both emitted-nine
nongrowing predecessors. Each subsequent canonical predecessor is chosen
once, with its complete column map and original clock.
The existing actual [1,16] endpoint and all scalar inverse/balance
contracts are reused from their accepted original suppliers. -/
namespace P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196FourteenSourceEighteenZeroReturn
  (nongrowing_uncons overflow_uncons nongrowing_prefix actual_width_four_positive)
open Actual196FourteenSourceNineReturnSlice (growing_prefix_frame)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique nine_zero_ports)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "neutralLast[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenOuterLastRows
  let owner := `Actual196TwoFourteenOuterAncestry
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩
macro "neutralC01[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.C01FinalRowLocal
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "neutralPrefix[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let owner := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem three_twelve_nongrowing_source
    (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 2≤K)
    (mode : DecimalDigits.carry q K=0)
    (image : wordPrefix (nextColumns q K) 2=[3,12]) :
    wordPrefix q 2=[1,16] := by
  have cells := nongrowing_prefix q K 2 [3,12] ad room mode image
  obtain ⟨a,z,s,hs,ha,hz,hy,hv,tail⟩ := nongrowing_uncons cells
  obtain ⟨aEq,zEq,low⟩ := nongrowing_inverse_unique 3 a 0 0 z
    (by decide) (by decide) (by decide) ha (by decide) hz hy hv
  change a=1 at aEq
  change z=1 at zEq
  rw [low,zEq] at tail
  obtain ⟨b,r,s',hs',hb,hr,hy',hv',tail'⟩ := nongrowing_uncons tail
  obtain ⟨bEq,_rEq,_low'⟩ := nongrowing_inverse_unique 12 b 0 1 r
    (by decide) (by decide) (by decide) hb (by decide) hr hy' hv'
  change b=16 at bEq
  have empty : s'=[] := by cases tail' <;> rfl
  rw [hs,hs',empty,aEq,bEq]

private theorem three_twelve_eleven_growing_bound
    (V : Nat) (s : List Nat)
    (tail : OverflowTail [12,11,V] s 12 1 1) : V≤12 := by
  obtain ⟨a,z,s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons tail
  obtain ⟨r,hr,reverse⟩ := tail1.outer_carry
  obtain ⟨aEq,low,neutral⟩ := neutralLast[growing_plus_nine_balance]
    3 1 a z r (by decide) ha hz hr hy hv reverse
  have zone : z=1 := by
    by_cases zero : z=0
    · have impossible := (neutral zero).1
      omega
    · omega
  rw [zone] at aEq low
  change a=18 at aEq
  rw [low,aEq,zone] at tail1
  obtain ⟨b,w,s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,reverse2⟩ := tail2.outer_carry
  obtain ⟨bEq,low2⟩ := growing_source_balance 9 2 1 b w r2
    (by decide) (by decide) (by decide) hb hw hr2 hy2 hv2 reverse2
  rw [low2,bEq] at tail2
  obtain ⟨c,v,_s3,_hs3,_hc,hvbit,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  exact (growing_output_bounds 2 w V c v hw hvbit hy3 hv3).2

theorem actual_three_twelve_eleven_high_fourth_impossible
    (t W V : Nat) (d : Nat → Nat)
    (large : 13≤V) (room : 4≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[3,12,11,V]) : False := by
  have ad : Admissible W (columnSum d W) := canonical_admissible _ _ _ can
  have current0 : columnSum d W 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have current3 : columnSum d W 3=V :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have wide : 5≤W := by
    apply Nat.le_of_not_lt
    intro small
    have reflection := ad.2.2.2.1 0 (by omega)
    rw [show W-1-0=3 by omega] at reflection
    omega
  have positive := actual_width_four_positive t W d room can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomE : 4≤K := by omega
  have image := (neutralPrefix[prefix_congr] (nextColumns q K)
    (columnSum d W) W 4 room columnsE).trans word
  by_cases mode : DecimalDigits.carry q K=0
  · have firstTwo := congrArg (fun xs : List Nat => xs.take 2) image
    change wordPrefix (nextColumns q K) 2=[3,12] at firstTwo
    have source := three_twelve_nongrowing_source q K adE (by omega) mode firstTwo
    have source0 : q 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) source
    have source1 : q 1=16 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) source
    have previousPositive := actual_width_four_positive (t-1) K e roomE canE
    exact Direct196Overflow.ANongrowthEntry.actual_one_sixteen_impossible
      (t-1) K e previousPositive (by omega) canE source0 source1
  · have bound := carry_bounded q K adE.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 3 [12,11,V] q K adE roomE one image
    have tail : OverflowTail [12,11,V] (segment q 1 3) 12 1 1 := frame.2
    have upper := three_twelve_eleven_growing_bound V _ tail
    omega

private theorem fourteen_ten_neutral_nongrowing_sources
    (s : List Nat)
    (history : NoOverflow [14,10,9,9,6] s 0 0) :
    s=[7,5,4,9,13] ∨ s=[7,5,4,14,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons history
  obtain ⟨eq0,far0,low0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  change a0=7 at eq0
  change z0=0 at far0
  rw [low0,far0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨eq1,far1,low1⟩ := nongrowing_inverse_unique 10 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  change a1=5 at eq1
  change z1=0 at far1
  rw [low1,far1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨eq2,far2,low2⟩ := nine_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [low2,far2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases neutralC01[nine_zero_one_ports] a3 z3 ha3 hz3 hy3 hv3 with
    ⟨eq3,far3,low3⟩ | ⟨eq3,far3,low3⟩
  · rw [low3,far3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨eq4,_far4,_low4⟩ := nongrowing_inverse_unique 6 a4 0 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    change a4=13 at eq4
    cases tail4
    left
    rw [hs0,hs1,hs2,hs3,hs4,eq0,eq1,eq2,eq3,eq4]
  · rw [low3,far3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨eq4,_far4,_low4⟩ := nongrowing_inverse_unique 6 a4 1 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    change a4=12 at eq4
    cases tail4
    right
    rw [hs0,hs1,hs2,hs3,hs4,eq0,eq1,eq2,eq3,eq4]

private theorem seven_five_four_nongrowing_sources
    (j : Nat) (jbit : j<2) (s : List Nat)
    (history : NoOverflow [7,5,4,9+5*j,13-j] s 0 0) :
    s=[3,12,11,14+2*j,6+9*j] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons history
  obtain ⟨eq0,far0,low0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  change a0=3 at eq0
  change z0=1 at far0
  rw [low0,far0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨eq1,far1,low1⟩ := nongrowing_inverse_unique 5 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  change a1=12 at eq1
  change z1=1 at far1
  rw [low1,far1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨eq2,far2,low2⟩ := nongrowing_inverse_unique 4 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  change a2=11 at eq2
  change z2=1 at far2
  rw [low2,far2] at tail2
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  · obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨eq3,far3,low3⟩ := neutralC01[nine_one_one_ports]
      a3 z3 ha3 hz3 hy3 hv3
    rw [low3,far3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨eq4,_far4,_low4⟩ := nongrowing_inverse_unique 13 a4 1 0 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    change a4=6 at eq4
    cases tail4
    rw [hs0,hs1,hs2,hs3,hs4,eq0,eq1,eq2,eq3,eq4]
  · obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨eq3,far3,low3⟩ := nongrowing_inverse_unique 14 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    change a3=16 at eq3
    change z3=1 at far3
    rw [low3,far3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨eq4,_far4,_low4⟩ := nongrowing_inverse_unique 12 a4 1 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    change a4=15 at eq4
    cases tail4
    rw [hs0,hs1,hs2,hs3,hs4,eq0,eq1,eq2,eq3,eq4]

theorem actual_fourteen_ten_nine_nine_six_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,10,9,9,6]) : False := by
  have ad : Admissible W (columnSum d W) := canonical_admissible _ _ _ can
  have current0 : columnSum d W 0=14 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have current4 : columnSum d W 4=6 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have wide : 6≤W := by
    apply Nat.le_of_not_lt
    intro small
    have reflection := ad.2.2.2.1 0 (by omega)
    rw [show W-1-0=4 by omega] at reflection
    omega
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  have maxE : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomE : 5≤K := by omega
  have imageE := (neutralPrefix[prefix_congr] (nextColumns q K)
    (columnSum d W) W 5 room columnsE).trans word
  have modeE : DecimalDigits.carry q K=0 := by
    by_cases zero : DecimalDigits.carry q K=0
    · exact zero
    · exfalso
      have bounded := carry_bounded q K adE.2.2.1 K (Nat.le_refl K)
      have one : DecimalDigits.carry q K=1 := by omega
      have head := (growing_prefix_frame 14 [10,9,9,6] q K adE roomE one imageE).1
      change q 0=9 at head
      have y0 : nextColumns q K 0=14 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) imageE
      have outer := next_column_overflow_outer q K adE.1 one
      rw [y0,head] at outer
      omega
  have sameWidthE : K=W := by
    simpa only [nextWidth,modeE,if_true] using widthE
  have wideE : 6≤K := by omega
  have noE := nongrowing_prefix q K 5 [14,10,9,9,6] adE roomE modeE imageE
  have alternatives := fourteen_ten_neutral_nongrowing_sources (wordPrefix q 5) noE
  have fork : ∃ j, j<2 ∧ wordPrefix q 5=[7,5,4,9+5*j,13-j] := by
    rcases alternatives with first | second
    · exact ⟨0,by decide,first⟩
    · exact ⟨1,by decide,second⟩
  obtain ⟨j,jbit,sourceE⟩ := fork
  have positiveE := actual_width_four_positive (t-1) K e (by omega) canE
  obtain ⟨f,J,canF,widthF,columnsF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) K e positiveE canE
  let p := columnSum f J
  have adF : Admissible J p := canonical_admissible _ _ _ canF
  change nextWidth p J=K at widthF
  have maxF : nextWidth p J≤J+1 := by
    unfold nextWidth
    split <;> omega
  have roomF : 5≤J := by omega
  have imageF := (neutralPrefix[prefix_congr] (nextColumns p J)
    (columnSum e K) K 5 (by omega) columnsF).trans sourceE
  have modeF : DecimalDigits.carry p J=0 := by
    by_cases zero : DecimalDigits.carry p J=0
    · exact zero
    · exfalso
      have bounded := carry_bounded p J adF.2.2.1 J (Nat.le_refl J)
      have one : DecimalDigits.carry p J=1 := by omega
      have frame := growing_prefix_frame 7 [5,4,9+5*j,13-j] p J adF roomF one imageF
      exact Actual196TwoFourteenOuterOneZero.five_family_seven_five_growing_impossible
        [4,9+5*j,13-j] (segment p 1 4) frame.2
  have noF := nongrowing_prefix p J 5 [7,5,4,9+5*j,13-j] adF roomF modeF imageF
  have sourceF := seven_five_four_nongrowing_sources j jbit (wordPrefix p 5) noF
  have firstFour := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix p 4=[3,12,11,14+2*j] at firstFour
  exact actual_three_twelve_eleven_high_fourth_impossible
    ((t-1)-1) J (14+2*j) f (by omega) (by omega) canF firstFour

end P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion

#print axioms P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion.actual_three_twelve_eleven_high_fourth_impossible
#print axioms P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion.actual_fourteen_ten_nine_nine_six_impossible
