import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_next_rows; full explicit outer arguments: 12
example
    (s t u : PrefixCut) (p q pn qn zn yn : Nat)
    (hCurrent : UpperEdge s t p q 17 14)
    (hNext : UpperEdge t u pn qn zn yn)
    (hQ : q = 8 ∨ q = 17) :
    t.zLow = 1 ∧ t.zBack = 0 ∧ t.yLow = 1 ∧
      ((zn = 9 ∧ yn = 9 ∧ u.zLow = 1 ∧ u.zBack = 0) ∨
        (7 ≤ zn ∧ zn ≤ 8 ∧ 15 ≤ yn ∧ yn ≤ 18 ∧ u.zLow = 0)) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_next_rows s t u p q pn qn zn yn hCurrent hNext hQ

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_successor_gap; full explicit outer arguments: 15
example
    (s t u : PrefixCut) (p q pn qn zn yn an : Nat)
    (hCurrent : UpperEdge s t p q 17 14)
    (hNext : UpperEdge t u pn qn zn yn)
    (hQ : q = 8 ∨ q = 17)
    (hBack : t.yBack = 1)
    (hYA : an + 10 * (u.yLow + t.yBack) =
      2 * yn + t.yLow + u.yBack) :
    an = 0 ∨ (11 ≤ an ∧ an ≤ 18) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_successor_gap s t u p q pn qn zn yn an hCurrent hNext hQ hBack hYA

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_exit_is_departure; full explicit outer arguments: 18
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hLargeZ : 16 ≤ Z r) :
    r = j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_exit_is_departure S P Q Z Y A K m j r hRows hFirst hBand hAjLower hAjUpper hBad hClass hLargeZ

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_refinement_at_departure; full explicit outer arguments: 19
example
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hLargeZ : 16 ≤ Z r) :
    ReignitionRefinement S P Q Z Y A K m j r q ∧ r = j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_refinement_at_departure S P Q Z Y A K m j r q hRows hFirst hBand hAjLower hAjUpper hBad hRe hLargeZ

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.strict_exit_has_small_Z; full explicit outer arguments: 18
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hStrict : r < j) :
    Z r = 6 ∨ Z r = 7 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.strict_exit_has_small_Z S P Q Z Y A K m j r hRows hFirst hBand hAjLower hAjUpper hBad hClass hStrict

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_next_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_successor_gap
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_exit_is_departure
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_refinement_at_departure
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.strict_exit_has_small_Z
