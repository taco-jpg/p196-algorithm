import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196TwoFourteenPZeroAOneFiveNineEleven

/-! SOURCE_ONLY_UNCOMPILED. Actual [14,4] third18 and the [14,4,0] exclusion.
The accepted CP158 [7,2,v<=8] exclusion is consumed directly. The actual
nongrowing predecessor, canonical clock, full joins and raw relation remain.
-/

namespace P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
  (prefix_four actual_nongrowing_four_relation forward_head_gt_ten_nongrowing
   nongrowing_uncons)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique)
open Actual196TwoFourteenPZeroAOne (actual_seven_two_small_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

macro "fourteenFourAccepted1018[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem fourteen_four_first_cells
    (v w : Nat) (s : List Nat)
    (h : SevenColumn.NoOverflow [14,4,v,w] s 0 0) :
    s.getD 0 0=7 ∧ s.getD 1 0=2 ∧
      ∃ x z : Nat, x<19 ∧ z<2 ∧ s.getD 2 0=x ∧
        SevenColumn.carry x z=0 ∧
        v=SevenColumn.lowDigit x 0+SevenColumn.lowDigit x z := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hport0,hlow0⟩ := nongrowing_inverse_unique 14 A 0 0 a
    (by decide) (by decide) (by decide) hA (by decide) ha hy0 hv0
  have A7 : A=7 := by simpa using hAeq
  have a0 : a=0 := by simpa using hport0
  rw [hlow0,a0] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hport1,hlow1⟩ := nongrowing_inverse_unique 4 B 0 0 b
    (by decide) (by decide) (by decide) hB (by decide) hb hy1 hv1
  have B2 : B=2 := by simpa using hBeq
  have b0 : b=0 := by simpa using hport1
  rw [hlow1,b0] at tail1
  obtain ⟨x,z,s3,hs2,hx,hz,reverse,emission,_tail2⟩ := nongrowing_uncons tail1
  rw [hs0,hs1,hs2,A7,B2]
  exact ⟨rfl,rfl,x,z,hx,hz,rfl,reverse,emission⟩

theorem actual196_fourteen_four_third_history
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 2=[14,4]) :
    columnSum d W 2=18 ∧
      ∃ (e : Nat → Nat) (K : Nat),
        Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
        K=W ∧ 5≤K ∧ nextWidth (columnSum e K) K=W ∧
        (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
        carry (columnSum e K) K=0 ∧
        wordPrefix (columnSum e K) 3=[7,2,9] ∧
        SevenColumn.NoOverflow [14,4,18,columnSum d W 3]
          (wordPrefix (columnSum e K) 4) 0 0 := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  change columnSum d W 0=14 at h0
  change columnSum d W 1=4 at h1
  have prefix4 : wordPrefix (columnSum d W) 4=
      [14,4,columnSum d W 2,columnSum d W 3] := by
    rw [prefix_four,h0,h1]
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=
        [14,4,columnSum d W 2,columnSum d W 3] →
      carry q K=0 := by
    intro q K ad _room image
    have head := congrArg (fun s : List Nat => s.getD 0 0) image
    change nextColumns q K 0=14 at head
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨e,K,canE,width,next,join,zero,raw⟩ :=
    actual_nongrowing_four_relation k W 14 4 (columnSum d W 2)
      (columnSum d W 3) d hW hcanon prefix4 mode
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ canE
  obtain ⟨first,second,x,z,hx,hz,third,reverse,emission⟩ :=
    fourteen_four_first_cells (columnSum d W 2) (columnSum d W 3) _ raw
  change columnSum e K 0=7 at first
  change columnSum e K 1=2 at second
  change columnSum e K 2=x at third
  have reverseNat : (x+z)/10=0 := reverse
  have xle9 : x≤9 := by omega
  have x9 : x=9 := by
    by_cases small : x≤8
    · have priorPrefix : wordPrefix (columnSum e K) 4=
          [7,2,x,columnSum e K 3] := by
        rw [prefix_four,first,second,third]
      exact False.elim (actual_seven_two_small_impossible
        (k-1) K x (columnSum e K 3) e (by omega) small canE priorPrefix)
    · omega
  have z0 : z=0 := by omega
  have result : columnSum d W 2=18 := by
    simpa only [SevenColumn.lowDigit,x9,z0,Nat.reduceAdd,Nat.reduceMod] using emission
  have sourcePrefix : wordPrefix (columnSum e K) 3=[7,2,9] := by
    rw [Actual196FourteenSourceNineReturnSlice.prefix_three,first,second,third,x9]
  have fixedRaw : SevenColumn.NoOverflow [14,4,18,columnSum d W 3]
      (wordPrefix (columnSum e K) 4) 0 0 := by
    simpa only [result] using raw
  exact ⟨result,e,K,canE,ad,width,by omega,next,join,zero,sourcePrefix,fixedRaw⟩

theorem actual196_fourteen_four_zero_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,4,0]) : False := by
  have room := fourteenFourAccepted1018[actual_room_five_of_three]
    k W 14 4 0 d hcanon hprefix (by decide) (by decide)
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change columnSum d W 0=14 at h0
  change columnSum d W 1=4 at h1
  change columnSum d W 2=0 at h2
  have pair : wordPrefix (columnSum d W) 2=[14,4] := by
    rw [Actual196FourteenSourceEighteenZeroReturn.prefix_two,h0,h1]
  have result := actual196_fourteen_four_third_history k W d room hcanon pair
  have eighteen := result.1
  omega

theorem actual196_fourteen_four_plus_zero_nine_select_high
    (k W a b : Nat) (d : Nat → Nat)
    (ha : a<2) (hba : b≤a)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,4+9*a,9*b]) : a=1 := by
  by_cases a0 : a=0
  · have b0 : b=0 := by omega
    have zeroPrefix : wordPrefix (columnSum d W) 3=[14,4,0] := by
      simpa only [a0,b0,Nat.mul_zero,Nat.add_zero] using hprefix
    exact False.elim (actual196_fourteen_four_zero_impossible k W d hcanon zeroPrefix)
  · omega

#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_third_history
#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_plus_zero_nine_select_high
end P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen
