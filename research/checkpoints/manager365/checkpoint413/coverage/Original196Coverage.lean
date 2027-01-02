import P196.Direct196Nongrowth.IncomingEntryFrontier
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
import P196.Direct196Nongrowth.ThreeEntryElevenReturnIndexTwo
import P196.Direct196Nongrowth.ThreeEntryElevenReturnFourteenSharp
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteenSync
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighAntecedent
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowFourth
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZeroEarlier

/-!
CP411 coverage interface audit. SOURCE_ONLY_UNCOMPILED.
The two examples reuse existing exact global reductions. Each subsequent
#check is an OPEN proposition, not a theorem or an asserted exclusion.
No new logical composition, occurrence premise, axiom or proof is supplied.
-/
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.IncomingEntryFrontier
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open P196.Research.Actual196OuterTenReturnThirdColumns
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNine
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshPredecessor
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshTwoPrior
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing
open Actual196OneGrowthFirstHitSeventeenRestriction
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenSecond
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighAntecedent
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteenSync
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenSharp
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZeroEarlier
set_option autoImplicit false

example : Decimal196Conjecture ↔
      ∀ (t L : Nat) (d : Nat → Nat),
        110 ≤ t → Canonical (orbit 196 t) d L →
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) →
        Palindrome (orbit 196 (t + 1)) → GlobalCases t L d → False :=
  Direct196Nongrowth.GlobalFrontier.conjecture_iff_excluded_global_frontier

example : (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧ IncomingEntryCases t L d :=
  Direct196Nongrowth.IncomingEntryFrontier.not_conjecture_iff_incoming_entry_frontier

-- G_A: OPEN, with all original first-hit and selected-run inputs.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    carry (columnSum d L) L = 1 → NonfullA t L d → False) : Prop)

-- G_B: OPEN, with all original first-hit and selected-run inputs.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    carry (columnSum d L) L = 1 → Direct196Nongrowth.EntryFrontier.NonfullB t L d → False) : Prop)

-- G_K1: OPEN, with all original first-hit and selected-run inputs.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 1)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 1 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 1 W d e g → False) : Prop)

-- G_K2: OPEN, with all original first-hit and selected-run inputs.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 2)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 2 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 2 W d e g → False) : Prop)

-- G_K3: OPEN, with all original first-hit and selected-run inputs.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 3)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 3 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 3 W d e g → False) : Prop)

-- G_K4: OPEN, with all original first-hit and selected-run inputs.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 4)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 4 W d e g → False) : Prop)

/-!
The following OPEN queries bind the original raw first-hit inputs and a supplied
C12 r/count body. For count-one queries the SAME enriched i body is copied
literally from that record; no second selector or new actual occurrence is used.
The i=2 premise is the existing b267/c680 source-level event reduction. It does
not exclude count one. Richer branch-specific records are supplied refinements,
not facts proved by this file. All queries still require their exclusions.
-/

-- G_K3_HEAD10: OPEN. This is a proposition query, not a proof.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 3)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 3 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 3 W d e g →
    columnSum g W 0 = 10 → False) : Prop)

-- G_K3_HEAD11_COUNT0: OPEN. This is a proposition query, not a proof.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 3)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 3 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 3 W d e g →
    columnSum g W 0 = 11 →
    CountOneTenFreshLowData t L W d e g →
    ∀ (r count : Nat),
    (    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit))) →
    count = 0 → False) : Prop)

-- G_K3_COUNT1_DIRECT14: OPEN_WITH_IDENTIFIED_SAME_WITNESS_SHARPENING. This is a proposition query, not a proof.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 3)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 3 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 3 W d e g →
    columnSum g W 0 = 11 →
    CountOneTenFreshLowData t L W d e g →
    ∀ (r count : Nat),
    (    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit))) →
    count = 1 → ∀ (i : Nat),
    (ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit)) → i = 2 →
    ∀ (s : Nat), FourteenEntrySecond s r →
    FourteenSharpAt (ActualWidth r) W (ActualColumns (s+1))
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      (columnSum g W) → False) : Prop)

-- G_K3_COUNT1_FRESH9_LOW2: OPEN. This is a proposition query, not a proof.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 3)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 3 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 3 W d e g →
    columnSum g W 0 = 11 →
    CountOneTenFreshLowData t L W d e g →
    ∀ (r count : Nat),
    (    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit))) →
    count = 1 → ∀ (i : Nat),
    (ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit)) → i = 2 →
    ∀ (s : Nat), TenEntrySecond s r →
    ∀ (a : Nat), (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1) →
    TenFreshNineFourthAt a s r W →
    TenFreshLowHistoryAt a s r W 0 →
    TenFreshLowFourthCutsAt a 0 →
    ActualColumns a 2 = 2 → False) : Prop)

-- G_K3_COUNT1_FRESH9_LOW3: OPEN. This is a proposition query, not a proof.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 3)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 3 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 3 W d e g →
    columnSum g W 0 = 11 →
    CountOneTenFreshLowData t L W d e g →
    ∀ (r count : Nat),
    (    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit))) →
    count = 1 → ∀ (i : Nat),
    (ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit)) → i = 2 →
    ∀ (s : Nat), TenEntrySecond s r →
    ∀ (a : Nat), (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1) →
    TenFreshNineFourthAt a s r W →
    TenFreshLowHistoryAt a s r W 1 →
    TenLowThreeResidualAt a s r W L i (columnSum g W) (columnSum e L) →
    TenLowThreeSevenSixteenSyncAt a s r W L i (columnSum g W) (columnSum e L) →
    TenLowThreeNineZeroEarlierAt a s r W L i (columnSum g W) (columnSum e L) →
    ActualColumns a 2 = 3 → False) : Prop)

-- G_K3_COUNT1_FRESH9_HIGH: OPEN. This is a proposition query, not a proof.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 3)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 3 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 3 W d e g →
    columnSum g W 0 = 11 →
    CountOneTenFreshLowData t L W d e g →
    ∀ (r count : Nat),
    (    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit))) →
    count = 1 → ∀ (i : Nat),
    (ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit)) → i = 2 →
    ∀ (s : Nat), TenEntrySecond s r →
    ∀ (a : Nat), (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1) →
    TenFreshNineFourthAt a s r W →
    ∀ (bit : Nat), bit < 2 → ActualColumns a 2 = 11 + bit →
    TenFreshHighAntecedentAt a s r W bit → False) : Prop)

-- G_K3_COUNT1_FRESH14: OPEN. This is a proposition query, not a proof.
#check ((∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 3)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 3 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 3 W d e g →
    columnSum g W 0 = 11 →
    CountOneTenFreshLowData t L W d e g →
    ∀ (r count : Nat),
    (    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit))) →
    count = 1 → ∀ (i : Nat),
    (ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit)) → i = 2 →
    ∀ (s : Nat), TenEntrySecond s r →
    ∀ (b : Nat), TenFreshFourteenOrigin b s →
    TenFreshFourteenSecondAt b s r → False) : Prop)

-- Audit requests only; none has been executed by Lean in this task.
#print axioms Direct196Nongrowth.GlobalFrontier.conjecture_iff_excluded_global_frontier
#print axioms Direct196Nongrowth.IncomingEntryFrontier.not_conjecture_iff_incoming_entry_frontier
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory.first_hit_ten_fresh_low_history
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_supplied_entry_event_index_two
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnIndexTwo.refine_supplied_count_one_entry_index_two
