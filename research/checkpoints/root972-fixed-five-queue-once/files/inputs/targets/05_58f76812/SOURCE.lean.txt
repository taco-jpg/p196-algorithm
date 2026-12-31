import Lean
import P196.Direct196Overflow.COneAOneEighthNonzero
import P196.Direct196Overflow.COneOnePairedNine

/-!
SOURCE_ONLY_UNCOMPILED.
Actual-history application of the uniform paired-nine theorem. The actual
R row is fixed by its canonical digits. Both future maps, both nongrowing
modes, and the incoming cut belong to that SAME R/P/current history.
The original actual predecessor factory supplies the SAME growing G.
No clock or width guard is supplied by the caller. Complete raw64
predecessor coverage includes the16 formerly filtered alternatives.
-/
namespace Direct196Overflow.COneAOneActualNinePair
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.EighthBoundaryLift
open Direct196Overflow.COneOnePairedNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseActualNineRoom[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneEighthNonzero
  let space := `Direct196Overflow.COneAOneEighthNonzero
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseActualNinePrefix[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

set_option maxHeartbeats 0 in
private theorem raw_growing_shape_checked :
    (fastPrefixPredecessors [1,7,7,8,14,14,9]).all
      (fun w => decide (w.getD 0 0=10 ∧
        (w.getD 6 0=2 ∨ w.getD 6 0=11)))=true := by
  decide +kernel

theorem raw_growing_seventh_shape
    (w : List Nat)
    (member : w ∈ fastPrefixPredecessors [1,7,7,8,14,14,9]) :
    w.getD 0 0=10 ∧ (w.getD 6 0=2 ∨ w.getD 6 0=11) := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp raw_growing_shape_checked) w member)

/-- An actual R eighth9 forces its ninth9 under the retained SAME future
cut and maps. The actual growing predecessor and all its maps are returned.
The following R coefficient and values1/2/3 are not excluded. -/
theorem actual_c1a1_nine_pair
    (t n : Nat) (d p current : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[1,7,7,8,14,14,9])
    (adP : Admissible n p)
    (zeroR : carry (columnSum d n) n=0)
    (zeroP : carry p n=0)
    (mapR : ∀ j,j<n → nextColumns (columnSum d n) n j=p j)
    (mapP : ∀ j,j<n → nextColumns p n j=current j)
    (cut : OneZeroCut n 7 (columnSum d n) p)
    (nine : columnSum d n 7=9) :
    columnSum d n 8=9 ∧ p 7=9 ∧ p 8=9 ∧
    OneZeroCut n 9 (columnSum d n) p ∧
    ∃ a K, Canonical (orbit 196 (t-1)) a K ∧ K+1=n ∧
      Admissible K (columnSum a K) ∧ carry (columnSum a K) K=1 ∧
      nextWidth (columnSum a K) K=n ∧
      (∀ j,j<n → nextColumns (columnSum a K) K j=columnSum d n j) ∧
      wordPrefix (columnSum a K) 7 ∈ fastPrefixPredecessors [1,7,7,8,14,14,9] ∧
      (columnSum a K 7=7 ∨ columnSum a K 7=16) ∧
      (columnSum a K 8=2 ∨ columnSum a K 8=11) := by
  obtain ⟨e,W,canE,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canE
  have three : 3≤n := by omega
  have adR := canonical_admissible _ _ _ can
  have room9 : 9≤n :=
    reuseActualNineRoom[room_of_head] n (columnSum d n) three adR head
  have room : 10≤n := by
    by_cases large : 10≤n
    · exact large
    have n9 : n=9 := by omega
    have h2 : columnSum d n 2=7 :=
      congrArg (fun w : List Nat => w.getD 2 0) head
    have h6 : columnSum d n 6=9 :=
      congrArg (fun w : List Nat => w.getD 6 0) head
    have symmetric := adR.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega] at symmetric
    omega
  have clock : 0<t := by omega
  obtain ⟨a,K,canA,next,maps⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t n d clock can
  let q := columnSum a K
  have adG : Admissible K q := canonical_admissible _ _ _ canA
  change nextWidth q K=n at next
  have upperK : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomK : 9≤K := by omega
  have image : wordPrefix (nextColumns q K) 7=[1,7,7,8,14,14,9] :=
    (reuseActualNinePrefix[prefix_congr] (nextColumns q K) (columnSum d n)
      n 7 (by omega) maps).trans head
  have ordinary := actual_mem_prefixPredecessors q K 7 adG (by decide) (by omega)
  rw [image] at ordinary
  have member : wordPrefix q 7 ∈ fastPrefixPredecessors [1,7,7,8,14,14,9] :=
    fastPrefixPredecessors_mem_iff.mpr ordinary
  obtain ⟨first,previous⟩ := raw_growing_seventh_shape (wordPrefix q 7) member
  change q 0=10 at first
  change q 6=2 ∨ q 6=11 at previous
  have growth := inferredGrowth_actual K n q (columnSum d n) (by omega)
    adG next maps
  change (if q 0=9 then
      (if (wordPrefix (columnSum d n) 7).getD 0 0=10 then 1 else 0)
      else if 10≤q 0 then 1 else 0)=carry q K at growth
  rw [first] at growth
  simp only [show ¬(10:Nat)=9 by decide,if_false,Nat.le_refl,if_true] at growth
  have growing : carry q K=1 := growth.symm
  have exactWidth : K+1=n := by
    simpa only [nextWidth,growing,show ¬(1:Nat)=0 by decide,if_false] using next
  subst n
  have paired := growing_paired_nine_advance K 7 q (columnSum d (K+1))
    p current (by decide) (by omega) adG adR adP growing zeroR zeroP
    maps mapR mapP cut previous nine
  rcases paired with ⟨rNext,pHere,pNext,lastCut,gHere,gNext⟩
  exact ⟨rNext,pHere,pNext,lastCut,a,K,canA,rfl,adG,growing,
    next,maps,member,gHere,gNext⟩

#print axioms raw_growing_seventh_shape
#print axioms actual_c1a1_nine_pair
end Direct196Overflow.COneAOneActualNinePair
