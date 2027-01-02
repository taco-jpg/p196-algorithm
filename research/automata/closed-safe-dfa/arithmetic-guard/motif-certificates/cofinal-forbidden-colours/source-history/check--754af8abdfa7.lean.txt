import P196.OriginalMotifCofinalForbiddenColour
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifScalarFromProfile
open P196.OriginalMotifScalarReturnedNormalForm
open P196.OriginalMotifEighteenObstruction
open P196.OriginalMotifSpatialPeriod (iterPairs_restart)
open P196.OriginalArithmeticGuard.CurrentBadComplement (noBadDFA)
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
open P196.OriginalMotifCofinalForbiddenColour
set_option autoImplicit false
#check (scalar_edge_colour :
  ∀ {a b : Frame} (e : MotifEdge a b)
    (x y : Nat) (hx : a.motif = [x]) (hy : b.motif = [y]),
    (y % 2 = 0 ∨ y = 9) ∧ (x = 18 → y = 18))
#check (returned_scalar_colour :
  ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0)
    (hs : ∀ j, j ≤ p → ∃ x : Nat, (f j).motif = [x]),
    ∀ j, j ≤ p → ∀ x : Nat, (f j).motif = [x] →
      x ≠ 18 ∧ (x % 2 = 0 ∨ x = 9))
#check (no_returned_attachment_of_cofinal_forbidden_colour :
  ∀ (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (hblocks : ∀ T H : Nat, ∃ t n a : Nat, ∃ xs ys : List Nat,
      T ≤ t ∧ H ≤ n ∧ (a = 18 ∨ (a % 2 ≠ 0 ∧ a ≠ 9)) ∧
      (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs =
        xs ++ (List.replicate n a ++ ys))
    (u p : Nat) (hp : 0 < p)
    (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0)
    (hs : ∀ j, j < p → noBadDFA.accepts ((f j).word 0))
    (hne : (f 0).motif ≠ []) (k : Nat)
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (f 0).word k),
    False)
#check (actual_infinite_colour_cofinal_blocks :
  ∀ (q : Nat → Nat) (L threshold : Nat) (c : Candidate)
    (hc : ActualProfile q L threshold c)
    (i : Fin c.1.1.length) (hi : c.2 i = none),
    ∀ T H : Nat, ∃ t n : Nat, ∃ xs ys : List Nat,
      T ≤ t ∧ H ≤ n ∧
      (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs =
        xs ++ (List.replicate n (c.1.1.getD i.val 0) ++ ys))
#check (no_returned_attachment_of_forbidden_stock :
  ∀ (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (i : Fin c.1.1.length) (hi : c.2 i = none)
    (hbad : c.1.1.getD i.val 0 = 18 ∨
      (c.1.1.getD i.val 0 % 2 ≠ 0 ∧ c.1.1.getD i.val 0 ≠ 9))
    (u p : Nat) (hp : 0 < p)
    (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0)
    (hs : ∀ j, j < p → noBadDFA.accepts ((f j).word 0))
    (hne : (f 0).motif ≠ []) (k : Nat)
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (f 0).word k),
    False)
#print axioms P196.OriginalMotifCofinalForbiddenColour.scalar_edge_colour
#print axioms P196.OriginalMotifCofinalForbiddenColour.returned_scalar_colour
#print axioms P196.OriginalMotifCofinalForbiddenColour.no_returned_attachment_of_cofinal_forbidden_colour
#print axioms P196.OriginalMotifCofinalForbiddenColour.actual_infinite_colour_cofinal_blocks
#print axioms P196.OriginalMotifCofinalForbiddenColour.no_returned_attachment_of_forbidden_stock
