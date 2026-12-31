import Lean
import P196.Agent104P620Witness.FastInverse
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.EighthBoundaryLift

/-!
SOURCE_ONLY_UNCOMPILED.
The saved complete64 raw predecessors of [1,7,7,8,14,14,9] all have
head10 and seventh coefficient2 or11. Their eighth-boundary projection
cannot produce zero. The proof uses the full raw list, including all16
heads previously removed by the4194-state filter; no such filter is needed.
Only one SAME actual predecessor and its original full map are used.
No inverse row is regenerated and no prior proof is replayed.
-/
namespace Direct196Overflow.COneAOneEighthNonzero
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.EighthBoundaryLift
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseC1a1Zero[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

set_option maxHeartbeats 0 in
private theorem raw_zero_boundary_checked :
    (fastPrefixPredecessors [1,7,7,8,14,14,9]).all
      (fun w => decide (liftCandidates w [1,7,7,8,14,14,9] [0] = [])) = true := by
  decide +kernel

theorem raw_zero_boundary_empty
    (w : List Nat)
    (member : w ∈ fastPrefixPredecessors [1,7,7,8,14,14,9]) :
    liftCandidates w [1,7,7,8,14,14,9] [0] = [] := by
  exact of_decide_eq_true ((List.all_eq_true.mp raw_zero_boundary_checked) w member)

private theorem room_of_head (n : Nat) (q : Nat → Nat)
    (three : 3 ≤ n) (ad : Admissible n q)
    (head : wordPrefix q 7 = [1,7,7,8,14,14,9]) : 9 ≤ n := by
  have h0 := congrArg (fun w : List Nat => w.getD 0 0) head
  change q 0 = 1 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) head
  change q 1 = 7 at h1
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) head
  change q 2 = 7 at h2
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) head
  change q 3 = 8 at h3
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) head
  change q 4 = 14 at h4
  have h5 := congrArg (fun w : List Nat => w.getD 5 0) head
  change q 5 = 14 at h5
  have h6 := congrArg (fun w : List Nat => w.getD 6 0) head
  change q 6 = 9 at h6
  by_cases room : 9 ≤ n
  · exact room
  have casesN : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases casesN with case3 | case4 | case5 | case6 | case7 | case8
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 2 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 3 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 4 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 5 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 0 (by decide)
    change q 0 = q 6 at symmetric
    omega
  · subst n
    have symmetric := ad.2.2.2.1 1 (by decide)
    change q 1 = q 6 at symmetric
    omega

/-- The actual C1a1 seven-column head can never be followed by zero.
No clock, width, previous invariant membership or guessed predecessor
is supplied by the caller. -/
theorem actual_c1a1_eighth_ne_zero
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [1,7,7,8,14,14,9]) :
    columnSum d n 7 ≠ 0 := by
  intro zero
  obtain ⟨e, W, canE, lower, upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth, _⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canE
  have three : 3 ≤ n := by omega
  have adD := canonical_admissible _ _ _ can
  have room : 9 ≤ n := room_of_head n (columnSum d n) three adD head
  have clock : 0 < t := by omega
  obtain ⟨a, K, canA, next, maps⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t n d clock can
  let q := columnSum a K
  have ad : Admissible K q := canonical_admissible _ _ _ canA
  change nextWidth q K = n at next
  have upperK : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have roomK : 8 ≤ K := by omega
  have image : wordPrefix (nextColumns q K) 7 = [1,7,7,8,14,14,9] :=
    (reuseC1a1Zero[prefix_congr] (nextColumns q K) (columnSum d n)
      n 7 (by omega) maps).trans head
  have ordinary := actual_mem_prefixPredecessors q K 7 ad (by decide) (by omega)
  rw [image] at ordinary
  have member : wordPrefix q 7 ∈ fastPrefixPredecessors [1,7,7,8,14,14,9] :=
    fastPrefixPredecessors_mem_iff.mpr ordinary
  have impossible := raw_zero_boundary_empty (wordPrefix q 7) member
  have lifted := actual_eighth_lift K n q (columnSum d n) [0]
    roomK ad next maps (List.mem_singleton.mpr zero)
  rw [head, impossible] at lifted
  exact List.not_mem_nil lifted

#print axioms raw_zero_boundary_empty
#print axioms actual_c1a1_eighth_ne_zero
end Direct196Overflow.COneAOneEighthNonzero
