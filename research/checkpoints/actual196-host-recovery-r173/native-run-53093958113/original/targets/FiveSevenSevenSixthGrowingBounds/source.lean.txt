import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
import P196.Actual196FourteenSourceNineReturnSlice03
import P196.Actual196TwoFourteenOuterLastRows

/-! SOURCE_ONLY_UNCOMPILED.
The two growing sixth-column bounds used in the actual101415929
continuation. All scalar balances, including the plus-nine boundary,
are reused from accepted providers. No old scalar proof is repeated. -/
namespace P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "boundPrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "boundLast[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenOuterLastRows
  let declaration := `Actual196TwoFourteenOuterAncestry ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem five_seven_seven_prefix
    (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 3≤K) (mode : carry q K=1)
    (word : wordPrefix (nextColumns q K) 3=[5,7,7]) :
    q 2=5+9*carry q (K-2) ∧ carry q 3=carry q (K-2) := by
  have y0 : nextColumns q K 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have y1 : nextColumns q K 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have y2 : nextColumns q K 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  obtain ⟨q0,low1⟩ := boundPrior[growing_head_small]
    (q 0) (carry q 1) (carry q (K-1)) 5 (by decide) (by decide)
    (boundPrior[growing_head] q K 5 ad mode y0)
  change q 0=14 at q0
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance
    q K 1 5 2 1 ad (by decide) (by omega) mode
    (by decide) (by decide) (by decide) q0 low1
    (by have index : K-1+1=K := by omega
        simpa only [index] using mode) y1
  exact growing_actual_interior_balance q K 2 2 5 (carry q (K-1))
    ad (by decide) (by omega) mode (by decide) (by decide)
    (by have h:=carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le _ _); omega)
    q1 low2 (by congr 1 <;> omega) y2

private theorem output_bound
    (q : Nat → Nat) (K i A p V : Nat)
    (ad : Admissible K q) (positive : 0<i) (fit : i<K)
    (mode : carry q K=1) (previous : q (i-1)=A+9*p)
    (low : carry q i=p) (high : carry q (K-(i-1))=p)
    (output : nextColumns q K i=V) :
    A≤V+1 ∧ V≤A+10 := by
  have pBound : p<2 := by
    have h := carry_bounded q K ad.2.2.1 i (by omega)
    rw [low] at h
    omega
  have zBound : carry q (K-i)<2 := by
    have h := carry_bounded q K ad.2.2.1 (K-i) (Nat.sub_le _ _)
    omega
  have back := boundPrior[high_transition] q K (i-1) ad (by omega)
  have index : i-1+1=i := by omega
  rw [index,previous,high] at back
  have reversePrevious : SevenColumn.carry (A+9*p) (carry q (K-i))=p :=
    back.symm
  have emission := boundPrior[growing_emission] q K i ad positive fit mode
  rw [output,previous,low] at emission
  exact growing_output_bounds A p V (q i) (carry q (K-i))
    pBound zBound reversePrevious emission

theorem growing_five_seven_seven_nine_eleven_sixth_lower
    (q : Nat → Nat) (K V : Nat)
    (ad : Admissible K q) (room : 6≤K) (mode : carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[5,7,7,9,11,V]) :
    6≤V := by
  have short := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (nextColumns q K) 3=[5,7,7] at short
  obtain ⟨q2,low3⟩ := five_seven_seven_prefix q K ad (by omega) mode short
  have y3 : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have y4 : nextColumns q K 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have y5 : nextColumns q K 5=V :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  obtain ⟨q3,low4⟩ := growing_actual_interior_balance q K 3 5 4 (carry q (K-2))
    ad (by decide) (by omega) mode (by decide) (by decide)
    (by have h:=carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le _ _); omega)
    q2 low3 (by congr 1 <;> omega) y3
  obtain ⟨q4,low5⟩ := growing_actual_interior_balance q K 4 4 7 (carry q (K-3))
    ad (by decide) (by omega) mode (by decide) (by decide)
    (by have h:=carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le _ _); omega)
    q3 low4 (by congr 1 <;> omega) y4
  have bound := output_bound q K 5 7 (carry q (K-4)) V
    ad (by decide) (by omega) mode q4 low5 rfl y5
  omega

theorem growing_five_seven_seven_fourteen_ten_sixth_upper
    (q : Nat → Nat) (K V : Nat)
    (ad : Admissible K q) (room : 6≤K) (mode : carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[5,7,7,14,10,V]) :
    V≤11 := by
  have short := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (nextColumns q K) 3=[5,7,7] at short
  obtain ⟨q2,low3⟩ := five_seven_seven_prefix q K ad (by omega) mode short
  have y3 : nextColumns q K 3=14 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have y4 : nextColumns q K 4=10 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have y5 : nextColumns q K 5=V :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  obtain ⟨q3,low4,_terminal⟩ := boundLast[growing_actual_plus_nine_balance]
    q K 3 5 (carry q (K-2)) ad (by decide) (by omega) mode
    (by have h:=carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le _ _); omega)
    q2 low3 (by congr 1 <;> omega) y3
  obtain ⟨q4,low5⟩ := growing_actual_interior_balance q K 4 9 1 (carry q (K-3))
    ad (by decide) (by omega) mode (by decide) (by decide)
    (by have h:=carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le _ _); omega)
    q3 low4 (by congr 1 <;> omega) y4
  have bound := output_bound q K 5 1 (carry q (K-4)) V
    ad (by decide) (by omega) mode q4 low5 rfl y5
  omega

#print axioms growing_five_seven_seven_nine_eleven_sixth_lower
#print axioms growing_five_seven_seven_fourteen_ten_sixth_upper
end P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
