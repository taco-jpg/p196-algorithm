import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED.
Actual [10,18,11,9] has the SAME nongrowing predecessor
[5,9,5,9+5*a], with a<2 and every physical port retained.
Both neutral-nine alternatives remain. No whole595 exclusion is claimed.
-/
namespace Direct196Overflow.BTenEighteenElevenNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_four actual_width_five_three)
open Actual196FourteenSourceEighteenZeroReturn
  (mode_ten_eighteen_four actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "tenEighteenElevenNineCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "tenEighteenElevenNineInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "tenEighteenElevenNineEighteen" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_zero_eighteen))
open Lean in
macro "tenEighteenElevenNineNeutral" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_one_nine))
open Lean in
macro "tenEighteenElevenNineCut" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.nongrowing_next_cut))

def TenEighteenElevenNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[10,18,11,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ 3≤t-1 ∧ a<2 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    NoOverflow [10,18,11,9] (wordPrefix (columnSum r R) 4) 0 0 ∧
    wordPrefix (columnSum r R) 4=[5,9,5,9+5*a] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=a ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,a,1,-1,true⟩ ∧
    (a=0 → 9≤R)

theorem previous_ten_eighteen_eleven_nine
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,18,11,9]) :
    TenEighteenElevenNineEarlierAt t n d := by
  have d0 : columnSum d n 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=18 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have adD : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have wide : 8≤n := by
    by_cases enough : 8≤n
    · exact enough
    · rcases (show n=5 ∨ n=6 ∨ n=7 by omega) with h5 | h6 | h7
      · have center := adD.2.2.2.2 2 (by omega) (by omega)
        rw [d2] at center
        omega
      · have reflected := adD.2.2.2.1 2 (by omega)
        rw [show n-1-2=3 by omega,d2,d3] at reflected
        omega
      · have center := adD.2.2.2.2 3 (by omega) (by omega)
        rw [d3] at center
        omega
  obtain ⟨r,R,canR,width,next,maps,zero,relation⟩ :=
    actual_nongrowing_four_relation t n 10 18 11 9 d room can head
      (mode_ten_eighteen_four 11 9)
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have wideR : 8≤R := by omega
  have clockR := actual_width_five_three (t-1) R r (by omega) canR
  have clock : 4≤t := by omega
  have cell0 := tenEighteenElevenNineCell q R 0 0 0 10 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := tenEighteenElevenNineInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := tenEighteenElevenNineCell q R 1 0 0 18 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,low2,far2⟩ := tenEighteenElevenNineEighteen _ _ _ cell1
  have cell2 := tenEighteenElevenNineCell q R 2 0 0 11 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,far3,low3⟩ := tenEighteenElevenNineInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have cell3 := tenEighteenElevenNineCell q R 3 0 1 9 ad (by omega) zero low3 far3
    ((maps 3 (by omega)).trans d3)
  obtain ⟨far4raw,neutral⟩ := tenEighteenElevenNineNeutral _ _ _ cell3
  have far4 : carry q (R-4)=1 := far4raw
  obtain ⟨a,abit,q3,low4⟩ :
      ∃ a : Nat, a<2 ∧ q 3=9+5*a ∧ carry q 4=a := by
    rcases neutral with nine | fourteen
    · exact ⟨0,by decide,nine.1,nine.2⟩
    · exact ⟨1,by decide,fourteen.1,fourteen.2⟩
  have source : wordPrefix q 4=[5,9,5,9+5*a] := by
    rw [prefix_four,q0,q1,q2,q3]
  have selectedRoom : a=0 → 9≤R := by
    intro a0
    by_cases enough : 9≤R
    · exact enough
    · have eight : R=8 := by omega
      have collision := far4
      rw [show R-4=4 by omega,low4,a0] at collision
      omega
  have cut1 := tenEighteenElevenNineCut q R 0 0 0 zero low1 far1
  have cut2 := tenEighteenElevenNineCut q R 1 0 0 zero low2 far2
  have cut3 := tenEighteenElevenNineCut q R 2 0 1 zero low3 far3
  have cut4 := tenEighteenElevenNineCut q R 3 a 1 zero low4 far4
  exact ⟨can,head,wide,clock,r,R,a,canR,ad,width,wideR,clockR,abit,
    next,maps,zero,relation,source,low1,far1,low2,far2,low3,far3,low4,far4,
    cut1,cut2,cut3,cut4,selectedRoom⟩

#print axioms Direct196Overflow.BTenEighteenElevenNineReturn.previous_ten_eighteen_eleven_nine
#print axioms Direct196Overflow.BTenEighteenElevenNineReturn.TenEighteenElevenNineEarlierAt
end Direct196Overflow.BTenEighteenElevenNineReturn
