import P196.Actual196TwoFourteenPZeroWidthBoundary

/-! A supplied actual [1,10,18,U] history is refined on its original two predecessors.
The CP152/153 selections and their proofs are imported unchanged. -/
namespace P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroPrehistory Actual196TwoFourteenPZeroAZero
open Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open Actual196TwoFourteenPZeroWidthBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def SelectedFourth (U : Nat) : Prop :=
  U=11 ∨ U=12 ∨ U=13 ∨ U=17 ∨ U=18

def IncomingFourthCases (U a y v : Nat) : Prop :=
  (U=11 ∧ a=0 ∧ y=1 ∧ v=0) ∨
  (U=11 ∧ a=1 ∧ y=5 ∧ v=1) ∨
  (U=12 ∧ a=0 ∧ y=1 ∧ v=1) ∨
  (U=12 ∧ a=1 ∧ y=6 ∧ v=0) ∨
  (U=13 ∧ a=0 ∧ y=2 ∧ v=0) ∨
  (U=13 ∧ a=1 ∧ y=6 ∧ v=1) ∨
  (U=17 ∧ a=0 ∧ y=4 ∧ v=0) ∨
  (U=17 ∧ a=1 ∧ y=8 ∧ v=1) ∨
  (U=18 ∧ a=1 ∧ y=9 ∧ v=0)

/- Resource isolation: this arithmetic lemma has only ordinary Nat
parameters. The original physical proof supplies its exact SAME-row equation. -/
private theorem growing_fourth_scalar
    (x n U : Nat) (hx : x≤18) (hn : n≤1) (hU : 11≤U)
    (emission : U=(x+1)%10+(18+(x+n)/10)%10) :
    (x+1)/10=(x+n)/10 ∧ x+9=U+9*((x+1)/10) := by
  revert emission
  by_cases small : x≤8
  · have low : (x+1)/10=0 := by omega
    have high : (x+n)/10=0 := by omega
    have digit : (x+1)%10=x+1 := by omega
    intro emission
    rw [high,digit] at emission
    change U=x+1+8 at emission
    refine ⟨by rw [low,high],?_⟩
    rw [low]
    omega
  · by_cases nine : x=9
    · subst x
      intro emission
      have bound : (18+(9+n)/10)%10<10 := Nat.mod_lt _ (by decide)
      change U=0+(18+(9+n)/10)%10 at emission
      omega
    · have large : 10≤x := by omega
      have low : (x+1)/10=1 := by omega
      have high : (x+n)/10=1 := by omega
      have digit : (x+1)%10+10=x+1 := by omega
      intro emission
      rw [high] at emission
      change U=(x+1)%10+9 at emission
      refine ⟨by rw [low,high],?_⟩
      rw [low]
      omega

#check growing_fourth_scalar

private theorem eighteen_add_bit_division
    (n : Nat) (hn : n≤1) : (18+n)/10=1 := by omega

#check eighteen_add_bit_division

private theorem growing_fourth_physical
    (q : Nat → Nat) (K U x : Nat) (ad : Admissible K q)
    (hK : 4≤K) (ho : DecimalDigits.carry q K=1)
    (word : wordPrefix q 4=[10,18,18,x])
    (image : nextColumns q K 3=U) (hU : 11≤U) :
    ∃ a n, a<2 ∧ n<2 ∧ x+9=U+9*a ∧
      DecimalDigits.carry q 1=1 ∧ DecimalDigits.carry q 2=1 ∧
      DecimalDigits.carry q 3=1 ∧ DecimalDigits.carry q 4=a ∧
      DecimalDigits.carry q (K-1)=1 ∧
      DecimalDigits.carry q (K-2)=1 ∧
      DecimalDigits.carry q (K-3)=a ∧
      DecimalDigits.carry q (K-4)=n := by
  have index1 : 1<K := Nat.lt_of_lt_of_le (by decide : 1<4) hK
  have index2 : 2<K := Nat.lt_of_lt_of_le (by decide : 2<4) hK
  have index3 : 3<K := Nat.lt_of_lt_of_le (by decide : 3<4) hK
  have sub2 : K-1-1=K-2 := Nat.sub_sub K 1 1
  have sub3 : K-1-2=K-3 := Nat.sub_sub K 1 2
  have sub4 : K-1-3=K-4 := Nat.sub_sub K 1 3
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=10 at h0
  change q 1=18 at h1
  change q 2=18 at h2
  change q 3=x at h3
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
  have low2 : DecimalDigits.carry q 2=1 := by
    change (q 1+DecimalDigits.carry q 1)/10=1
    rw [h1,low1]
  have low3 : DecimalDigits.carry q 3=1 := by
    change (q 2+DecimalDigits.carry q 2)/10=1
    rw [h2,low2]
  have low4 : DecimalDigits.carry q 4=(x+1)/10 := by
    change (q 3+DecimalDigits.carry q 3)/10=(x+1)/10
    rw [h3,low3]
  have nx := ad.2.2.1 3 index3
  rw [h3] at nx
  have nb := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (Nat.sub_le K 4)
  have ab := DecimalDigits.carry_bounded q K ad.2.2.1 4 hK
  have cut3 := (folded_carry_transition q K 3 index3 ad.2.2.2.1).2
  rw [sub4,h3] at cut3
  have delay := folded_delay_update q K 2 index2 ad.2.2.2.1
  rw [sub3,h2] at delay
  have emission := folded_emission_overflow q K 3 index3 ho
  rw [image,h3,low3,delay,cut3] at emission
  have scalar :=
    growing_fourth_scalar x (DecimalDigits.carry q (K-4)) U nx nb hU emission
  have high2 := (folded_carry_transition q K 2 index2 ad.2.2.2.1).2
  rw [sub3,h2] at high2
  have cut3Bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le K 3)
  have high2one : DecimalDigits.carry q (K-2)=1 :=
    high2.trans (eighteen_add_bit_division (DecimalDigits.carry q (K-3)) cut3Bound)
  have high1 := (folded_carry_transition q K 1 index1 ad.2.2.2.1).2
  rw [sub2,h1,high2one] at high1
  have high1one : DecimalDigits.carry q (K-1)=1 := high1
  refine ⟨DecimalDigits.carry q 4,DecimalDigits.carry q (K-4),
    Nat.lt_succ_of_le ab,Nat.lt_succ_of_le nb,?_,
    low1,low2,low3,rfl,high1one,high2one,?_,rfl⟩
  · rw [low4]
    exact scalar.2
  · rw [low4,cut3]
    exact scalar.1.symm

#check growing_fourth_physical

private theorem nongrowing_fourth_physical
    (q : Nat → Nat) (K x y v : Nat) (ad : Admissible K q)
    (hK : 4≤K) (ho : DecimalDigits.carry q K=0)
    (word : wordPrefix q 4=[5,9,9,y])
    (image0 : nextColumns q K 0=10)
    (image3 : nextColumns q K 3=x)
    (hv : v<2) (linear : x=2*y+v) :
    y<10 ∧ DecimalDigits.carry q 1=0 ∧
      DecimalDigits.carry q 2=0 ∧ DecimalDigits.carry q 3=0 ∧
      DecimalDigits.carry q 4=0 ∧
      DecimalDigits.carry q (K-1)=0 ∧
      DecimalDigits.carry q (K-2)=0 ∧
      DecimalDigits.carry q (K-3)=0 ∧
      DecimalDigits.carry q (K-4)=v := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=5 at h0
  change q 1=9 at h1
  change q 2=9 at h2
  change q 3=y at h3
  have low1 : DecimalDigits.carry q 1=0 := by
    simp [DecimalDigits.carry,h0]
  have low2 : DecimalDigits.carry q 2=0 := by
    change (q 1+DecimalDigits.carry q 1)/10=0
    rw [h1,low1]
  have low3 : DecimalDigits.carry q 3=0 := by
    change (q 2+DecimalDigits.carry q 2)/10=0
    rw [h2,low2]
  have upper1Bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
  have emit0 := folded_emission_no_overflow q K 0 (by omega) ad.2.2.2.1 ho
  rw [image0,h0] at emit0
  change 10=5+(5+DecimalDigits.carry q (K-1))%10 at emit0
  have high1 : DecimalDigits.carry q (K-1)=0 := by omega
  have high2 := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 from by omega,h1,high1] at high2
  have high2zero : DecimalDigits.carry q (K-2)=0 := by omega
  have high3 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 from by omega,h2,high2zero] at high3
  have high3zero : DecimalDigits.carry q (K-3)=0 := by omega
  have high4 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 from by omega,h3,high3zero] at high4
  have small : y+DecimalDigits.carry q (K-4)<10 := by omega
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+DecimalDigits.carry q 3)/10=0
    rw [h3,low3]
    omega
  have emit3 := folded_emission_no_overflow q K 3 (by omega) ad.2.2.2.1 ho
  rw [show K-1-3=K-4 from by omega,image3,h3,low3] at emit3
  have physical : DecimalDigits.carry q (K-4)=v := by omega
  exact ⟨by omega,low1,low2,low3,low4,high1,high2zero,high3zero,physical⟩

#check nongrowing_fourth_physical

end P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
