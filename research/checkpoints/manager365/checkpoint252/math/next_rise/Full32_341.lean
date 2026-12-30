import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.upper_family_Q_not_nine; full explicit arguments: 7
example (s t : PrefixCut) (p q z y : Nat)
    (h : HighExitFamilies s t p q z y)  :
  q ≠ 9 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.upper_family_Q_not_nine s t p q z y h

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.before_exit_even; full explicit arguments: 12
example
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hrm : r < m) (hNotNine : Q r ≠ 9)  :
  ∀ i, i < r → Q i % 2 = 0 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.before_exit_even P Q Z Y A K m r hRows hFirst hrm hNotNine

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.FirstSourceReignition; full explicit arguments: 5
example (S P : Nat → Nat) (K r q : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.FirstSourceReignition S P K r q) ↔ (
4 ≤ q ∧ q ≤ r ∧ 10 ≤ S q ∧ S q ≤ 14 ∧
  (∀ i, 4 ≤ i → i < q → S i ≤ 9) ∧
  (∀ i, 4 ≤ i → i ≤ q → carry S i = 0) ∧
  carry S (q + 1) = 1 ∧ backCarry S K q = 1 ∧
  backCarry S K (q + 1) ≤ 1 ∧
  P q + 20 = 2 * S q + backCarry S K (q + 1)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_exists; full explicit arguments: 11
example
    (S P : Nat → Nat) (K r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hrK : r < K) (hPSmall : ∀ i, i ≤ r → P i ≤ 9)
    (hReset : carry S 4 = 0)
    (hExists : ∃ i, 4 ≤ i ∧ i ≤ r ∧ 10 ≤ S i)  :
  ∃ q, FirstSourceReignition S P K r q := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_exists S P K r hS hNG hSP hrK hPSmall hReset hExists

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_predecessor; full explicit arguments: 12
example
    (S P : Nat → Nat) (K r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hrK : r < K) (hPSmall : ∀ i, i ≤ r → P i ≤ 9)
    (hRe : FirstSourceReignition S P K r q) (hq5 : 5 ≤ q)  :
  ((S (q - 1) ≤ 4 ∧ backCarry S K (q - 1) = 0 ∧
        P (q - 1) = 2 * S (q - 1) + 1) ∨
      (S (q - 1) = 9 ∧ backCarry S K (q - 1) = 1 ∧ P (q - 1) = 9)) ∧
      P (q - 1) % 2 = 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_predecessor S P K r q hS hNG hSP hrK hPSmall hRe hq5

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionBeforeRows; full explicit arguments: 7
example (s t : PrefixCut) (source p q z inner : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionBeforeRows s t source p q z inner) ↔ (
(s.previousQ = 4 ∧ source = 10 ∧ p = 0 ∧ q = 0 ∧ z = 4 ∧ inner = 0 ∧
    s.qLow = 0 ∧ s.qBack = 0 ∧ s.zLow = 0 ∧ s.zBack = 0 ∧
    t.zLow = 0 ∧ t.zBack = 1) ∨
  (s.previousQ = 14 ∧ source = 14 ∧ p = 9 ∧ q = 18 ∧ z = 14 ∧ inner = 1 ∧
    s.qLow = 1 ∧ s.qBack = 1 ∧ s.zLow = 1 ∧ s.zBack = 1 ∧
    t.zLow = 1 ∧ t.zBack = 0) ∨
  (s.previousQ = 18 ∧ source = 10 ∧ p = 0 ∧ q = 0 ∧ z = 9 ∧ inner = 0 ∧
    s.qLow = 1 ∧ s.qBack = 0 ∧
    ((s.zLow = 1 ∧ s.zBack = 0 ∧ t.zLow = 1 ∧ t.zBack = 0) ∨
      (s.zLow = 0 ∧ s.zBack = 1 ∧ t.zLow = 0 ∧ t.zBack = 1))) ∨
  (s.previousQ = 18 ∧ source = 13 ∧ p = 7 ∧ q = 14 ∧ z = 14 ∧ inner = 1 ∧
    s.qLow = 1 ∧ s.qBack = 1 ∧ s.zLow = 0 ∧ s.zBack = 1 ∧
    t.zLow = 1 ∧ t.zBack = 1)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionAtExitRows; full explicit arguments: 6
example (source p q z y inner : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionAtExitRows source p q z y inner) ↔ (
(source = 11 ∧ p = 3 ∧ q = 7 ∧ z = 16 ∧ (y = 12 ∨ y = 13) ∧ inner = 1) ∨
  (source = 14 ∧ p = 8 ∧ q = 16 ∧ z = 16 ∧ (y = 12 ∨ y = 13) ∧ inner = 0) ∨
  (source = 12 ∧ p = 4 ∧ q = 8 ∧ z = 17 ∧ y = 14 ∧ inner = 0) ∨
  (source = 14 ∧ p = 8 ∧ q = 17 ∧ z = 17 ∧ y = 14 ∧ inner = 0)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionRefinement; full explicit arguments: 11
example (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionRefinement S P Q Z Y A K m j r q) ↔ (
ClassifiedExit S P Q Z Y A K m j r ∧
  FirstSourceReignition S P K r q ∧
  PrefixInvariant (samePrefixCut P Q Z Y K q) ∧
  UpperEdge (samePrefixCut P Q Z Y K q)
    (samePrefixCut P Q Z Y K (q + 1)) (P q) (Q q) (Z q) (Y q) ∧
  backCarry P K q = 0 ∧
  (∀ i, i < r → Q i % 2 = 0) ∧
  (q = 4 → S 3 = 0 ∧ P 3 = 2 ∧ Q 3 = 4 ∧
    S 4 = 10 ∧ P 4 = 0 ∧ Q 4 = 0 ∧ Z 4 = 4 ∧ Y 4 = 9) ∧
  (5 ≤ q →
    (((S (q - 1) ≤ 4 ∧ backCarry S K (q - 1) = 0 ∧
        P (q - 1) = 2 * S (q - 1) + 1) ∨
      (S (q - 1) = 9 ∧ backCarry S K (q - 1) = 1 ∧ P (q - 1) = 9)) ∧
      P (q - 1) % 2 = 1 ∧ (Q (q - 1) = 14 ∨ Q (q - 1) = 18))) ∧
  (q < r → Y q = 9 ∧
    ReignitionBeforeRows (samePrefixCut P Q Z Y K q)
      (samePrefixCut P Q Z Y K (q + 1))
      (S q) (P q) (Q q) (Z q) (backCarry S K (q + 1))) ∧
  (q = r → Q (q - 1) = 18 ∧
    (S (q - 1) = 4 ∨ S (q - 1) = 9) ∧
    ReignitionAtExitRows (S q) (P q) (Q q) (Z q) (Y q)
      (backCarry S K (q + 1)))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_for_large_z_exit; full explicit arguments: 21
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r) (hLarge : 16 ≤ Z r)  :
  ∃ q, ReignitionRefinement S P Q Z Y A K m j r q := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_for_large_z_exit S P Q Z Y A K m j r hS hNG hSP hReset hStart hRows hFirst hInitial hBand hClass hLarge

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.frozen_local_first_S12_path; full explicit arguments: 0
example  :
  EarlierEdge (witnessCut 6) (witnessCut 7) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 7) (witnessCut 8) 0 0 0 9 9 ∧
    EarlierEdge (witnessCut 8) (witnessCut 9) 1 2 4 4 9 ∧
    EarlierEdge (witnessCut 9) (witnessCut 0) 0 0 0 4 9 ∧
    EarlierEdge (witnessCut 0) (witnessCut 1) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 1) localExitCut 12 4 8 17 14 ∧
    (witnessCut 7).sourceLow = 0 ∧ (witnessCut 7).sourceBack = 0 ∧
    (0 ≤ 9 ∧ 1 ≤ 9 ∧ 0 ≤ 9 ∧ 4 ≤ 9 ∧ 10 ≤ 12) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.frozen_local_first_S12_path

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_refinement_before_exit; full explicit arguments: 22
example
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hRe : FirstSourceReignition S P K r q) (hqrStrict : q < r)  :
  ReignitionRefinement S P Q Z Y A K m j r q := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_refinement_before_exit S P Q Z Y A K m j r q hS hNG hSP hStart hRows hFirst hInitial hBand hClass hRe hqrStrict

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.upper_family_Q_not_nine
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.before_exit_even
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.FirstSourceReignition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_exists
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.first_reignition_predecessor
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionBeforeRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionAtExitRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.ReignitionRefinement
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_for_large_z_exit
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.frozen_local_first_S12_path
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_refinement_before_exit

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.rising_row_of_positive_predecessor; full explicit outer arguments: 20
example
    (s t : PrefixCut) (source p q z inner previousP : Nat)
    (hEdge : UpperEdge s t p q z 9) (hI : PrefixInvariant s)
    (hLow : s.yLow = 0) (hBack : s.yBack = 1)
    (hPBack : s.pBack = 0) (hEven : q % 2 = 0)
    (hPreviousImage : s.previousQ = 2 * previousP)
    (hPreviousPositive : 0 < previousP)
    (hSource : 10 ≤ source) (hSourceUpper : source ≤ 14)
    (hInner : inner ≤ 1) (hImage : p + 20 = 2 * source + inner)  :
  (s.previousQ = 4 ∨ s.previousQ = 14 ∨ s.previousQ = 18) ∧
      ReignitionBeforeRows s t source p q z inner := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.rising_row_of_positive_predecessor s t source p q z inner previousP hEdge hI hLow hBack hPBack hEven hPreviousImage hPreviousPositive hSource hSourceUpper hInner hImage

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.rising_row_of_positive_predecessor

example (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hLow : carry S i = 1) (hNext : carry S (i + 1) = 0) :
    S i ≤ 4 ∧ backCarry S K i = 0 ∧
      P i = 2 * S i + 1 + backCarry S K (i + 1) :=
  Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.source_one_return_ports S P K i h hLow hNext

example (S P : Nat → Nat) (K q d : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.SourcePulseReturnAt S P K q d ↔
    (q < d ∧ (∀ i, q + 1 ≤ i → i ≤ d → carry S i = 1) ∧
    carry S (d + 1) = 0 ∧ S d ≤ 4 ∧ backCarry S K d = 0 ∧
    P d = 2 * S d + 1 + backCarry S K (d + 1)) := Iff.rfl

example (S P : Nat → Nat) (K r q : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.SourcePulseAlternative S P K r q ↔
    (r ≤ q + 5 ∨ ∃ d, d ≤ q + 5 ∧ d < r ∧ SourcePulseReturnAt S P K q d

/- If the same first Y-high is not within five columns, the true source
carry returns to zero within five columns, with its complete local image.
No assertion is made that it remains zero after this first return. -/) := Iff.rfl

example (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q) (hqr : q < r) :
    SourcePulseAlternative S P K r q :=
  Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.reignition_before_exit_returns S P Q Z Y A K m j r q hS hNG hSP hRows hFirst hRe hqr

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.source_one_return_ports
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.SourcePulseReturnAt
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.SourcePulseAlternative
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.reignition_before_exit_returns

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.pulse_returns_of_before_rows; full explicit outer arguments: 14
example
    (S P Q Z Y : Nat → Nat) (K r a : Nat)
    (hStart : ReignitionBeforeRows (samePrefixCut P Q Z Y K a)
      (samePrefixCut P Q Z Y K (a + 1))
      (S a) (P a) (Q a) (Z a) (backCarry S K (a + 1)))
    (hOne : carry S (a + 1) = 1)
    (hEdges : ∀ i, a ≤ i → i < r →
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9)
    (hImages : ∀ i, a < i → i < r → LowImagePorts S P K i)
    (hPBack : ∀ i, a ≤ i → i ≤ r → backCarry P K i = 0)
    (hBits : ∀ i, a + 1 ≤ i → i ≤ r → carry S i ≤ 1)  :
  SourcePulseAlternative S P K r a := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.pulse_returns_of_before_rows S P Q Z Y K r a hStart hOne hEdges hImages hPBack hBits

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.pulse_returns_of_before_rows

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase; full explicit arguments: 5
example (s : PrefixCut) (previous low zl zb : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase s previous low zl zb) ↔ (
s.previousQ = previous ∧ s.qLow = low ∧ s.zLow = zl ∧ s.zBack = zb
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases; full explicit arguments: 7
example (s t : PrefixCut) (source p q z inner : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases s t source p q z inner) ↔ (
s.pBack = 0 ∧ t.pBack = 0 ∧
  s.yLow = 0 ∧ s.yBack = 1 ∧ t.yLow = 0 ∧ t.yBack = 1 ∧
  ((source = 0 ∧ p = 2 ∧ q = 4 ∧ z = 4 ∧ inner = 1 ∧
      ReturnPhase s 0 0 1 0 ∧ s.qBack = 0 ∧ ReturnPhase t 4 0 0 0) ∨
    (source = 3 ∧ p = 7 ∧ q = 14 ∧ z = 14 ∧ inner = 0 ∧
      ReturnPhase s 18 1 0 1 ∧ s.qBack = 1 ∧ ReturnPhase t 14 1 1 1) ∨
    (source = 4 ∧ p = 9 ∧ q = 18 ∧ z = 9 ∧ inner = 0 ∧
      s.previousQ = 0 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
      ((s.zLow = 1 ∧ s.zBack = 0 ∧ ReturnPhase t 18 1 1 0) ∨
        (s.zLow = 0 ∧ s.zBack = 1 ∧ ReturnPhase t 18 1 0 1))) ∨
    (source = 4 ∧ p = 9 ∧ q = 18 ∧ z = 14 ∧ inner = 0 ∧
      ReturnPhase s 14 1 1 1 ∧ s.qBack = 1 ∧ ReturnPhase t 18 1 1 0))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows; full explicit arguments: 7
example (S P Q Z Y : Nat → Nat) (K d : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows S P Q Z Y K d) ↔ (
Y (d + 1) = 9 ∧
  (S d = 0 →
    S (d + 1) = 10 ∧ P (d + 1) = 0 ∧ Q (d + 1) = 0 ∧ Z (d + 1) = 4 ∧
    carry S (d + 2) = 1 ∧ backCarry S K (d + 2) = 0 ∧
    ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 0 1) ∧
  (S d = 3 →
    S (d + 1) = 4 ∧ P (d + 1) = 9 ∧ Q (d + 1) = 18 ∧ Z (d + 1) = 14 ∧
    carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 1 ∧
    ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 18 1 1 0) ∧
  (S d = 4 →
    (S (d + 1) = 0 ∧ P (d + 1) = 0 ∧ Q (d + 1) = 0 ∧ Z (d + 1) = 9 ∧
      carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 0 ∧
      ((ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 1 0 ∧
          ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 1 0) ∨
        (ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 0 1 ∧
          ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 0 1))) ∨
    (S (d + 1) = 3 ∧ P (d + 1) = 7 ∧ Q (d + 1) = 14 ∧ Z (d + 1) = 14 ∧
      carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 1 ∧
      ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 0 1 ∧
      ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 14 1 1 1))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition; full explicit arguments: 8
example (S P Q Z Y : Nat → Nat) (K r d : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition S P Q Z Y K r d) ↔ (
ReturnRowCases (samePrefixCut P Q Z Y K d)
    (samePrefixCut P Q Z Y K (d + 1))
    (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)) ∧
  (d + 1 < r →
    ReturnSuccessorRows S P Q Z Y K d ∧
    (carry S (d + 2) = 1 ↔ S d = 0) ∧
    (carry S (d + 2) = 0 ↔ S d = 3 ∨ S d = 4))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition; full explicit arguments: 23
example
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqd : q < d) (hdr : d < r)
    (hLow : carry S d = 1) (hDrop : carry S (d + 1) = 0)  :
  SourceReturnTransition S P Q Z Y K r d := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition S P Q Z Y A K m j r q d hS hNG hSP hRows hFirst hBand hRe hqd hdr hLow hDrop

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition; full explicit arguments: 21
example
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hReturn : SourcePulseReturnAt S P K q d) (hdr : d < r)  :
  SourceReturnTransition S P Q Z Y K r d := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition S P Q Z Y A K m j r q d hS hNG hSP hRows hFirst hBand hRe hReturn hdr

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition; full explicit arguments: 0
example  :
  let s : EarlierCut := ⟨1, 0, ⟨0, 0, 0, 0, 1, 0, 0, 1⟩⟩
    let t : EarlierCut := ⟨0, 1, ⟨4, 0, 0, 0, 0, 0, 0, 1⟩⟩
    let u : EarlierCut := ⟨1, 0, ⟨0, 0, 0, 0, 0, 1, 0, 1⟩⟩
    PrefixInvariant s.prefix ∧ PrefixInvariant t.prefix ∧ PrefixInvariant u.prefix ∧
    EarlierEdge s t 0 2 4 4 9 ∧ EarlierEdge t u 10 0 0 4 9 ∧
    s.sourceLow = 1 ∧ t.sourceLow = 0 ∧ u.sourceLow = 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.later_rising_edge_rows; full explicit outer arguments: 23
example
    (S P Q Z Y A : Nat → Nat) (K m j r q a : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqa : q ≤ a) (har : a < r)
    (hLow : carry S a = 0) (hNext : carry S (a + 1) = 1)  :
  PrefixInvariant (samePrefixCut P Q Z Y K a) ∧
      10 ≤ S a ∧ S a ≤ 14 ∧ backCarry S K a = 1 ∧
      backCarry S K (a + 1) ≤ 1 ∧
      P a + 20 = 2 * S a + backCarry S K (a + 1) ∧
      0 < P (a - 1) ∧ Q (a - 1) = 2 * P (a - 1) ∧
      (Q (a - 1) = 4 ∨ Q (a - 1) = 14 ∨ Q (a - 1) = 18) ∧
      Y a = 9 ∧
      ReignitionBeforeRows (samePrefixCut P Q Z Y K a)
        (samePrefixCut P Q Z Y K (a + 1))
        (S a) (P a) (Q a) (Z a) (backCarry S K (a + 1)) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.later_rising_edge_rows S P Q Z Y A K m j r q a hS hNG hSP hRows hFirst hBand hRe hqa har hLow hNext

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.every_rising_edge_before_exit_returns; full explicit outer arguments: 18
example
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)  :
  ∀ a, q ≤ a → a < r → carry S a = 0 → carry S (a + 1) = 1 →
      SourcePulseAlternative S P K r a := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.every_rising_edge_before_exit_returns S P Q Z Y A K m j r q hS hNG hSP hRows hFirst hBand hRe

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.later_rising_edge_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.every_rising_edge_before_exit_returns

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.first_rise_or_zero; full explicit outer arguments: 3
example (f : Nat → Nat) (a : Nat) (hStart : f a = 0)  :
  ∀ n, (∀ i, a ≤ i → i ≤ a + n → f i ≤ 1) →
      (∀ i, a ≤ i → i ≤ a + n → f i = 0) ∨
        ∃ d, a ≤ d ∧ d < a + n ∧
          (∀ i, a ≤ i → i ≤ d → f i = 0) ∧ f (d + 1) = 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.first_rise_or_zero f a hStart

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.NextSourceRiseAt; full explicit outer arguments: 3
example (S : Nat → Nat) (d a : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.NextSourceRiseAt S d a) ↔ (
d < a ∧ (∀ i, d + 1 ≤ i → i ≤ a → carry S i = 0) ∧
    carry S (a + 1) = 1
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnGapAlternative; full explicit outer arguments: 3
example (S : Nat → Nat) (r d : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnGapAlternative S r d) ↔ (
r ≤ d + 5 ∨ ∃ a, a ≤ d + 5 ∧ a < r ∧ NextSourceRiseAt S d a

/- The return rows cannot sustain six consecutive zero carry ports
while all five intervening actual rows remain before the SAME exit. -/
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_rows_reignite; full explicit outer arguments: 14
example
    (S P Q Z Y : Nat → Nat) (K r d : Nat)
    (hStart : ReturnRowCases (samePrefixCut P Q Z Y K d)
      (samePrefixCut P Q Z Y K (d + 1))
      (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)))
    (hDrop : carry S (d + 1) = 0)
    (hEdges : ∀ i, d < i → i < r →
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9)
    (hImages : ∀ i, d < i → i < r → LowImagePorts S P K i)
    (hPBack : ∀ i, d < i → i ≤ r → backCarry P K i = 0)
    (hBits : ∀ i, d + 1 ≤ i → i ≤ r → carry S i ≤ 1)  :
  SourceReturnGapAlternative S r d := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_rows_reignite S P Q Z Y K r d hStart hDrop hEdges hImages hPBack hBits

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_to_next_rise; full explicit outer arguments: 23
example
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqd : q < d) (hdr : d < r)
    (hLow : carry S d = 1) (hDrop : carry S (d + 1) = 0)  :
  SourceReturnTransition S P Q Z Y K r d ∧
      SourceReturnGapAlternative S r d ∧
      (S d = 0 → d + 1 < r → NextSourceRiseAt S d (d + 1)) ∧
      (S d = 3 → d + 2 < r →
        S (d + 2) = 10 ∧ P (d + 2) = 0 ∧ Q (d + 2) = 0 ∧
        Z (d + 2) = 9 ∧ backCarry S K (d + 3) = 0 ∧
        ReturnPhase (samePrefixCut P Q Z Y K (d + 3)) 0 0 1 0 ∧
        NextSourceRiseAt S d (d + 2)) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_to_next_rise S P Q Z Y A K m j r q d hS hNG hSP hRows hFirst hBand hRe hqd hdr hLow hDrop

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.recurrent_local_return_cycle; full explicit outer arguments: 0
example  :
  let C : Nat → EarlierCut := fun i =>
      match i % 4 with
      | 0 => witnessCut 0
      | 1 => witnessCut 1
      | 2 => witnessCut 2
      | _ => witnessCut 3
    let source : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 4
      | 1 => 10
      | 2 => 4
      | _ => 0
    let p : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 9
      | 1 => 0
      | 2 => 9
      | _ => 0
    let qcol : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 18
      | 1 => 0
      | 2 => 18
      | _ => 0
    (∀ i, PrefixInvariant (C i).prefix ∧ PrefixSafe (C i).prefix ∧
      (C i).prefix.previousQ % 2 = 0 ∧
      (C i).prefix.previousQ ≠ 9 ∧ (C i).prefix.pBack = 0) ∧
    (∀ i, EarlierEdge (C i) (C (i + 1)) (source i) (p i) (qcol i) 9 9) ∧
    (∀ i, carry source i = (C i).sourceLow) ∧
    (∀ n, (C (4 * n + 1)).sourceLow = 0 ∧
      (C (4 * n + 2)).sourceLow = 1 ∧
      (C (4 * n + 3)).sourceLow = 0 ∧
      (C (4 * n + 4)).sourceLow = 0 ∧
      (C (4 * n + 5)).sourceLow = 0 ∧
      (C (4 * n + 6)).sourceLow = 1) ∧
    (∀ n, NextSourceRiseAt source (4 * n + 2) (4 * n + 5)) ∧
    (∀ K m, ¬ FirstHighCut p K 3 m) ∧
    ReturnRowCases (witnessCut 2).prefix (witnessCut 3).prefix 4 9 18 9 0 ∧
    ReignitionBeforeRows (witnessCut 1).prefix (witnessCut 2).prefix 10 0 0 9 0 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.recurrent_local_return_cycle

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore.first_rise_or_zero
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.NextSourceRiseAt
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnGapAlternative
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_rows_reignite
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.return_to_next_rise
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.recurrent_local_return_cycle
