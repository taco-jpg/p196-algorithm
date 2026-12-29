import P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-! Source-only SAME1889 continuation. The generic10710 parent awaits its native gate. -/
namespace P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_ten_seven_ten_seventeen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,7,10,17]) : False := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  change columnSum d W 0=10 at h0
  change columnSum d W 1=7 at h1
  change columnSum d W 2=10 at h2
  have three : wordPrefix (columnSum d W) 3=[10,7,10] := by
    rw [prefix_three,h0,h1,h2]
  obtain ⟨e,K,_b,_can,ad,_width,room,_hb,_next,join,one,_word,_tail⟩ :=
    TenSevenTenGrowingSelection.actual196_ten_seven_ten_growing_history
      k W d hW hcanon three
  let q := columnSum e K
  have image := (image_four q K W d (by omega) join).trans hprefix
  obtain ⟨_head,tail⟩ := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
    10 [7,10,17] q K ad (by change 4≤K; omega) one image
  have rel : OverflowTail [7,10,17] (segment q 1 3) 9 0 1 := by
    simpa [overflowFirst,SevenColumn.carry] using tail
  have computed : overflowTailPred [7,10,17] 9 0 1=[] := by decide
  have mem := rel.mem_overflowTailPred
  rw [computed] at mem
  cases mem

theorem actual196_one_eight_eight_nine_growing_selection
    (k W : Nat) (d : Nat → Nat) (hW : 8≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,8,8,9]) :
    ∃ (e : Nat → Nat) (K p r : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 7≤K ∧ p<2 ∧ r<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[10,7+9*p,10,8+9*r] ∧
      DecimalDigits.carry (columnSum e K) 1=1 ∧
      DecimalDigits.carry (columnSum e K) 2=p ∧
      DecimalDigits.carry (columnSum e K) 3=1 ∧
      DecimalDigits.carry (columnSum e K) 4=r ∧
      DecimalDigits.carry (columnSum e K) (K-1)=p ∧
      DecimalDigits.carry (columnSum e K) (K-2)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-3)=r ∧
      OverflowTail [8,8,9] (segment (columnSum e K) 1 3) 10 1 1 ∧
      (p=0 → r=0) ∧ (K=7 → r=0) := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  have headOne := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  change columnSum d W 0=1 at headOne
  obtain ⟨e,K,can,next,join,one⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      k W d clock (by omega) hcanon headOne
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  change nextWidth q K=W at next
  change DecimalDigits.carry q K=1 at one
  have width : K+1=W := by simpa [nextWidth,one] using next
  have room : 7≤K := by omega
  have image := (image_four q K W d (by omega) join).trans hprefix
  obtain ⟨headRaw,tailRaw⟩ := growing_four_frame 1 8 8 9
    (by decide) (by decide) q K ad (by omega) one image
  have head : q 0=10 := by simpa only [Nat.reduceAdd] using headRaw
  have tail : OverflowTail [8,8,9] (segment q 1 3) 10 1 1 := by
    simpa only [Nat.reduceAdd] using tailRaw
  have out1 := congrArg (fun xs : List Nat => xs.getD 1 0) image
  have out2 := congrArg (fun xs : List Nat => xs.getD 2 0) image
  have out3 := congrArg (fun xs : List Nat => xs.getD 3 0) image
  change nextColumns q K 1=8 at out1
  change nextColumns q K 2=8 at out2
  change nextColumns q K 3=9 at out3
  let p := DecimalDigits.carry q (K-1)
  let z := DecimalDigits.carry q (K-2)
  let r := DecimalDigits.carry q (K-3)
  have bit (i : Nat) : DecimalDigits.carry q (K-i)<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-i) (by omega)
    omega
  have hp : p<2 := bit 1
  have hz : z<2 := bit 2
  have hr : r<2 := bit 3
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head]
  have balance1 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 1 1 7 1 ad (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using head) low1
    (by simpa only [Nat.sub_add_cancel (by omega : 1≤K)] using one) out1
  change q 1=7+9*p ∧ DecimalDigits.carry q 2=p at balance1
  have upper2 : DecimalDigits.carry q (K-2+1)=p := by
    dsimp [p]
    congr 1 <;> omega
  have balance2 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 7 1 p ad (by decide) (by omega) one (by decide) (by decide) hp
    (by simpa only [Nat.reduceSub] using balance1.1) balance1.2 upper2 out2
  change q 2=1+9*z ∧ DecimalDigits.carry q 3=z at balance2
  have upper3 : DecimalDigits.carry q (K-3+1)=z := by
    dsimp [z]
    congr 1 <;> omega
  have balance3 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 3 1 8 z ad (by decide) (by omega) one (by decide) (by decide) hz
    (by simpa only [Nat.reduceSub] using balance2.1) balance2.2 upper3 out3
  change q 3=8+9*r ∧ DecimalDigits.carry q 4=r at balance3
  have zOne : z=1 := by
    by_cases zero : z=0
    · exfalso
      have small : wordPrefix q 3=[10,7+9*p,1] := by
        rw [prefix_three,head,balance1.1,balance2.1,zero]
      have casesP : p=0 ∨ p=1 := by omega
      rcases casesP with pZero | pOne
      · exact TenSevenTenGrowingSelection.actual196_ten_seven_one_impossible
          (k-1) K e (by omega) can
          (by simpa only [pZero,Nat.mul_zero,Nat.add_zero] using small)
      · exact TenSevenTenGrowingSelection.actual196_ten_sixteen_one_impossible
          (k-1) K e (by omega) can
          (by simpa only [pOne,Nat.mul_one,Nat.reduceAdd] using small)
    · omega
  have word : wordPrefix q 4=[10,7+9*p,10,8+9*r] := by
    rw [prefix_four,head,balance1.1,balance2.1,balance3.1,zOne]
  have low3 : DecimalDigits.carry q 3=1 := by
    simpa only [zOne] using balance2.2
  have selected : p=0 → r=0 := by
    intro pZero
    by_cases rZero : r=0
    · exact rZero
    · have rOne : r=1 := by omega
      have bad : wordPrefix q 4=[10,7,10,17] := by
        simpa only [pZero,rOne,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using word
      exact False.elim (actual196_ten_seven_ten_seventeen_impossible
        (k-1) K e (by omega) can bad)
  have center : K=7 → r=0 := by
    intro seven
    have even := ad.2.2.2.2 3 (by omega) (by omega)
    rw [balance3.1] at even
    omega
  exact ⟨e,K,p,r,can,ad,width,room,hp,hr,next,join,one,word,low1,balance1.2,
    low3,balance3.2,rfl,zOne,rfl,tail,selected,center⟩

end P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming

#print axioms P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming.actual196_ten_seven_ten_seventeen_impossible
#print axioms P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming.actual196_one_eight_eight_nine_growing_selection
