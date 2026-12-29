import P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming

/-! SOURCE_ONLY_UNCOMPILED. SAME1889 p=0 continuation through actual107108.
The SAME1889 supplier still requires native acceptance. -/
namespace P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_ten_seven_ten_eight_growing_history
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,7,10,8]) :
    ∃ (e : Nat → Nat) (K b c : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 5≤K ∧ b<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[9,17,2+9*b] ∧
      OverflowTail [7,10] (segment (columnSum e K) 1 2) 9 0 1 ∧
      7≤K ∧ c<2 ∧ wordPrefix (columnSum e K) 4=[9,17,2+9*b,6+9*c] ∧
      DecimalDigits.carry (columnSum e K) 1=0 ∧
      DecimalDigits.carry (columnSum e K) 2=1 ∧
      DecimalDigits.carry (columnSum e K) 3=b ∧
      DecimalDigits.carry (columnSum e K) 4=c ∧
      DecimalDigits.carry (columnSum e K) (K-1)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-2)=b ∧
      DecimalDigits.carry (columnSum e K) (K-3)=c ∧
      OverflowTail [7,10,8] (segment (columnSum e K) 1 3) 9 0 1 ∧
      (K=7 → c=0) := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  change columnSum d W 0=10 at h0
  change columnSum d W 1=7 at h1
  change columnSum d W 2=10 at h2
  have three : wordPrefix (columnSum d W) 3=[10,7,10] := by
    rw [prefix_three,h0,h1,h2]
  obtain ⟨e,K,b,can,ad,width,room,hb,next,join,one,word3,tail2⟩ :=
    TenSevenTenGrowingSelection.actual196_ten_seven_ten_growing_history
      k W d hW hcanon three
  let q := columnSum e K
  have head := congrArg (fun xs : List Nat => xs.getD 0 0) word3
  have second := congrArg (fun xs : List Nat => xs.getD 1 0) word3
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word3
  change q 0=9 at head
  change q 1=17 at second
  change q 2=2+9*b at third
  change DecimalDigits.carry q K=1 at one
  have image := (image_four q K W d (by omega) join).trans hprefix
  have out2 := congrArg (fun xs : List Nat => xs.getD 2 0) image
  have out3 := congrArg (fun xs : List Nat => xs.getD 3 0) image
  change nextColumns q K 2=10 at out2
  change nextColumns q K 3=8 at out3
  have low1 : DecimalDigits.carry q 1=0 := by
    change (q 0+0)/10=0
    rw [head]
  have low2 : DecimalDigits.carry q 2=1 := by
    change (q 1+DecimalDigits.carry q 1)/10=1
    rw [second,low1]
  have high1 : DecimalDigits.carry q (K-1)=1 := by
    have mirror := ad.2.2.2.1 0 (by omega)
    have last : q (K-1)=9 := by
      simpa only [Nat.sub_zero] using mirror.symm.trans head
    have top : (q (K-1)+DecimalDigits.carry q (K-1))/10=1 := by
      calc
        (q (K-1)+DecimalDigits.carry q (K-1))/10 =
            DecimalDigits.carry q (K-1+1) := rfl
        _ = 1 := by
          rw [show K-1+1=K by omega]
          exact one
    rw [last] at top
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
    omega
  have upper2 : DecimalDigits.carry q (K-2+1)=1 := by
    rw [show K-2+1=K-1 by omega]
    exact high1
  have balance2 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 8 2 1 ad (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using second)
    low2 upper2 out2
  change q 2=2+9*DecimalDigits.carry q (K-2) ∧
    DecimalDigits.carry q 3=DecimalDigits.carry q (K-2) at balance2
  have high2 : DecimalDigits.carry q (K-2)=b := by omega
  have low3 : DecimalDigits.carry q 3=b := by
    simpa only [high2] using balance2.2
  have upper3 : DecimalDigits.carry q (K-3+1)=b := by
    rw [show K-3+1=K-2 by omega]
    exact high2
  let c := DecimalDigits.carry q (K-3)
  have hc : c<2 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
    dsimp [c]
    omega
  have balance3 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 3 2 6 b ad (by decide) (by omega) one (by decide) (by decide) hb
    (by simpa only [Nat.reduceSub] using third) low3 upper3 out3
  change q 3=6+9*c ∧ DecimalDigits.carry q 4=c at balance3
  have wide : 7≤K := by
    by_cases large : 7≤K
    · exact large
    · have small : K=5 ∨ K=6 := by omega
      rcases small with five | six
      · have mirror := ad.2.2.2.1 1 (by omega)
        rw [show K-1-1=3 by omega,second,balance3.1] at mirror
        omega
      · have mirror := ad.2.2.2.1 2 (by omega)
        rw [show K-1-2=3 by omega,third,balance3.1] at mirror
        omega
  have word4 : wordPrefix q 4=[9,17,2+9*b,6+9*c] := by
    rw [prefix_four,head,second,third,balance3.1]
  obtain ⟨_head,rawTail⟩ := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
    10 [7,10,8] q K ad (by change 4≤K; omega) one image
  have tail3 : OverflowTail [7,10,8] (segment q 1 3) 9 0 1 := by
    simpa [overflowFirst,SevenColumn.carry] using rawTail
  have center : K=7 → c=0 := by
    intro seven
    have even := ad.2.2.2.2 3 (by omega) (by omega)
    rw [balance3.1] at even
    omega
  exact ⟨e,K,b,c,can,ad,width,room,hb,next,join,one,word3,tail2,wide,hc,word4,
    low1,low2,low3,balance3.2,high1,high2,rfl,tail3,center⟩

theorem actual196_one_eight_eight_nine_zero_history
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
      (p=0 → r=0) ∧ (K=7 → r=0) ∧
      (p=0 →
        ∃ (a : Nat → Nat) (N b c : Nat),
          Canonical (orbit 196 ((k-1)-1)) a N ∧ Admissible N (columnSum a N) ∧
          N+1=K ∧ 5≤N ∧ b<2 ∧ nextWidth (columnSum a N) N=K ∧
          (∀ i, i<K → nextColumns (columnSum a N) N i=columnSum e K i) ∧
          DecimalDigits.carry (columnSum a N) N=1 ∧
          wordPrefix (columnSum a N) 3=[9,17,2+9*b] ∧
          OverflowTail [7,10] (segment (columnSum a N) 1 2) 9 0 1 ∧
          7≤N ∧ c<2 ∧ wordPrefix (columnSum a N) 4=[9,17,2+9*b,6+9*c] ∧
          DecimalDigits.carry (columnSum a N) 1=0 ∧
          DecimalDigits.carry (columnSum a N) 2=1 ∧
          DecimalDigits.carry (columnSum a N) 3=b ∧
          DecimalDigits.carry (columnSum a N) 4=c ∧
          DecimalDigits.carry (columnSum a N) (N-1)=1 ∧
          DecimalDigits.carry (columnSum a N) (N-2)=b ∧
          DecimalDigits.carry (columnSum a N) (N-3)=c ∧
          OverflowTail [7,10,8] (segment (columnSum a N) 1 3) 9 0 1 ∧
          (N=7 → c=0)) := by

  obtain ⟨e,K,p,r,can,ad,width,room,hp,hr,next,join,one,word,
    low1,low2,low3,low4,high1,high2,high3,tail,selected,center⟩ :=
    OneEightEightNineIncoming.actual196_one_eight_eight_nine_growing_selection
      k W d hW hcanon hprefix
  refine ⟨e,K,p,r,can,ad,width,room,hp,hr,next,join,one,word,
    low1,low2,low3,low4,high1,high2,high3,tail,selected,center,?_⟩
  intro pZero
  have rZero := selected pZero
  have entrance : wordPrefix (columnSum e K) 4=[10,7,10,8] := by
    simpa only [pZero,rZero,Nat.mul_zero,Nat.add_zero] using word
  exact actual196_ten_seven_ten_eight_growing_history
    (k-1) K e (by omega) can entrance

end P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming

#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming.actual196_ten_seven_ten_eight_growing_history

#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming.actual196_one_eight_eight_nine_zero_history
