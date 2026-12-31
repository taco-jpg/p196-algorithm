import Lean
import P196.Direct196Overflow.BTenThirteenSixFifteenRestriction

/-! Source-only continuation of the actual C01 final source families.
The existing actual 101315 source and accepted 5617 history are reused.
No extra width, age, or predecessor hypothesis is added to the public exclusion.
-/
namespace P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open _root_.Actual196FourteenSourceNineReturnSlice (prefix_three)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "existing101315[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenThirteenSixFifteenRestriction
  let space := `Direct196Overflow.BTenThirteenSixFifteenRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

theorem actual_ten_thirteen_fifteen_seventeen_zero_impossible
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (head : wordPrefix (columnSum d W) 5=[10,13,15,17,0]) : False := by
  have h0 : columnSum d W 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d W 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d W 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have h3 : columnSum d W 3=17 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have h4 : columnSum d W 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have head3 : wordPrefix (columnSum d W) 3=[10,13,15] := by
    rw [prefix_three,h0,h1,h2]
  obtain ⟨r,R,canR,widthR,roomR,mapsR,zeroR,source,low3,far3⟩ :=
    existing101315[actual_ten_thirteen_six_fifteen_source] t W 1 d
      (by decide) can head3
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have source4 := accepted136Ten[prefix_three_four] q 5 6 17 source
  obtain ⟨fourth,_history⟩ :=
    _root_.Actual196BandP1EscapeRestriction.actual_five_six_seventeen_history
      (t-1) R (q 3) r roomR canR source4
  have y3 : nextColumns q R 3=17 := (mapsR 3 (by omega)).trans h3
  have cell3 := accepted136Ten[ng_cell] q R 3 1 1 17
    ad (by omega) zeroR low3 far3 y3
  obtain ⟨_bound3,_bitLow4,_bitFar4,nextLow4,_reverse3,balance3⟩ := cell3
  have low4 : carry q 4=1 := by
    calc
      carry q 4 = (q 3+1)/10 := nextLow4
      _ = (18+1)/10 := congrArg (fun x : Nat => (x+1)/10) fourth
      _ = 1 := by decide
  have far4 : carry q (R-4)=0 := by
    have balance : 37=37+carry q (R-4) := by
      calc
        37 = 17+10*(carry q 4+1) := by rw [low4]
        _ = 2*(q 3)+1+carry q (R-4) := balance3
        _ = 37+carry q (R-4) := by rw [fourth]
    omega
  have y4 : nextColumns q R 4=0 := (mapsR 4 (by omega)).trans h4
  have cell4 := accepted136Ten[ng_cell] q R 4 1 0 0
    ad (by omega) zeroR low4 far4 y4
  obtain ⟨_bound4,_bitLow5,_bitFar5,nextLow5,reverse4,balance4⟩ := cell4
  omega

end P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion.actual_ten_thirteen_fifteen_seventeen_zero_impossible
