import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions

/-! New two-prefix restriction using the existing4194-state invariant.
The original checked100-row table, canonicality and orbit identification
are imported directly; no original invariant or table proof is repeated. -/
namespace P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn.Certificate
open SevenColumnKernel.PalindromeBridge
open Agent124.CodeCert Agent124.Forward
open Direct196Overflow.ForwardPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

macro "native28ForFourteen[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions
  let declaration := supplier ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private def savedDigit (t : Fin 100) : Nat → Nat :=
  native28ForFourteen[earlyDigit] t
private def savedWidth (t : Fin 100) : Nat :=
  native28ForFourteen[earlyWidth] t

private theorem saved_canonical (t : Fin 100) :
    Canonical (orbit 196 t.val) (savedDigit t) (savedWidth t) := by
  have can := native28ForFourteen[early_canonical] t
  have number := native28ForFourteen[early_number_eq_orbit] t.val t.isLt
  rw [number] at can
  exact can

private theorem early_missing :
    ∀ t : Fin 100,
      columnSum (savedDigit t) (savedWidth t) 0=14 →
      columnSum (savedDigit t) (savedWidth t) 1≠4 := by
  decide

private theorem lookup_missing :
    ∀ x : Fin 18,
      lookupC Agent124.FwdW3.fset (wordCode [14,4,x.val])=none := by
  decide

theorem actual_fourteen_four_extension
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 2=[14,4]) :
    wordPrefix (columnSum d W) 3=[14,4,18] := by
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
  change columnSum d W 0=14 at first
  change columnSum d W 1=4 at second
  by_cases late : 100≤t
  · obtain ⟨wide,member⟩ := late_prefix_mem t W d can late
    have ad := canonical_admissible _ _ _ can
    have bounded := ad.2.2.1 2 (by omega)
    have prefix : wordPrefix (columnSum d W) 3=
        [14,4,columnSum d W 2] := by
      simp only [wordPrefix_three,first,second]
    have third : columnSum d W 2=18 := by
      apply Classical.byContradiction
      intro different
      have small : columnSum d W 2<18 := by omega
      have missing := lookup_missing ⟨columnSum d W 2,small⟩
      change lookupC Agent124.FwdW3.fset
        (wordCode [14,4,columnSum d W 2])=none at missing
      unfold Agent124.Forward.Mem at member
      rw [prefix,missing] at member
      exact Bool.false_ne_true member
    simpa only [third] using prefix
  · have early : t<100 := Nat.lt_of_not_ge late
    let ix : Fin 100 := ⟨t,early⟩
    have savedCan := saved_canonical ix
    change Canonical (orbit 196 t) (savedDigit ix) (savedWidth ix) at savedCan
    obtain ⟨same,digits⟩ := canonical_unique can savedCan
    have width : 3≤W := by
      rw [same]
      exact (native28ForFourteen[early_rows_checked] ix).1
    have columns (j : Nat) (hj : j<W) :
        columnSum d W j=columnSum (savedDigit ix) (savedWidth ix) j := by
      change d j+d (W-1-j)=savedDigit ix j+savedDigit ix (savedWidth ix-1-j)
      rw [digits j hj,digits (W-1-j) (by omega),same]
    have firstSaved : columnSum (savedDigit ix) (savedWidth ix) 0=14 :=
      (columns 0 (by omega)).symm.trans first
    have secondSaved : columnSum (savedDigit ix) (savedWidth ix) 1=4 :=
      (columns 1 (by omega)).symm.trans second
    exact False.elim (early_missing ix firstSaved secondSaved)

theorem actual_fourteen_four_non_eighteen_impossible
    (t W x : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[14,4,x])
    (different : x≠18) : False := by
  have two := congrArg (List.take 2) word
  change wordPrefix (columnSum d W) 2=[14,4] at two
  have full := actual_fourteen_four_extension t W d can two
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) (word.symm.trans full)
  change x=18 at third
  exact different third

#print axioms actual_fourteen_four_extension
#print axioms actual_fourteen_four_non_eighteen_impossible
end P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen
