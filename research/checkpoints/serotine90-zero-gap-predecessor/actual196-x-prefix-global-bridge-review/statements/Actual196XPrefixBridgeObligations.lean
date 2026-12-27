import P196.Direct196Nongrowth.Actual196NineColumnImageExclusion
import P196.Direct196Nongrowth.OneNineClockFrontier

/-!
Statement skeleton only: no new theorem, axiom, occurrence claim, or
global exclusion is declared here. The exact imported full5 endpoint
excludes the zero ninth coefficient on any supplied actual canonical row.
It does not select that row from the complete first-hit frontier.

The Context parameter below must be filled by an existing, ownership-cleared
caller with its complete assumptions. It cannot silently be replaced by
an arbitrary orbit row or by a stronger selected prefix. The global last
pre-palindrome time and the actual24 local cut time are distinct variables;
their clock relation must be supplied by that caller.
-/
namespace P196.Direct196Nongrowth.Actual196XPrefixBridgeObligations

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false

def FirstHitFrame (t L : Nat) (d : Nat → Nat) : Prop :=
  110 ≤ t ∧
  Canonical (orbit 196 t) d L ∧
  (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
  Palindrome (orbit 196 (t + 1))

def XPrefixEight (x : Nat → Nat) (T : Nat) : Prop :=
  [columnSum x T 0, columnSum x T 1, columnSum x T 2,
   columnSum x T 3, columnSum x T 4, columnSum x T 5,
   columnSum x T 6, columnSum x T 7] = [10,5,12,11,4,9,13,5]

/-- A projection of the SAME witnesses in the retained actual24 history.
It deliberately does not assert all remaining fields of that history. -/
structure SameXProjection
    (t T Q : Nat) (x w : Nat → Nat) : Prop where
  canonical_x : Canonical (orbit 196 (t - 12)) x T
  canonical_w : Canonical (orbit 196 (t - 11)) w Q
  room : 12 ≤ T
  width : Q = T + 1
  growth : carry (columnSum x T) T = 1
  columns : ∀ i, i < Q →
    nextColumns (columnSum x T) T i = columnSum w Q i

/-- This is already a consequence of the selected full5 endpoint once
the SAME x,T and the eight coefficients have been supplied. This file
records its type without introducing a duplicate proved corollary. -/
def LocalZeroExclusionStatement : Prop :=
  ∀ (t T : Nat) (x : Nat → Nat),
    Canonical (orbit 196 (t - 12)) x T →
    9 ≤ T →
    XPrefixEight x T →
    columnSum x T 8 ≠ 0

/-- Exact missing selection obligation for one explicitly selected caller.
The supplied Context retains every guard and every other old witness.
No proof of this obligation is provided by this skeleton. -/
def SelectedSameXBridge
    (Context : Nat → Nat → (Nat → Nat) → Nat → Prop) : Prop :=
  ∀ (globalTime L : Nat) (d : Nat → Nat) (cutTime : Nat),
    FirstHitFrame globalTime L d →
    Context globalTime L d cutTime →
    ∃ (T Q : Nat) (x w : Nat → Nat),
      SameXProjection cutTime T Q x w ∧ XPrefixEight x T

/-- Needed only when using the retained actual24 future guard Pal(cutTime+7).
No existing first-hit row is silently identified with the local cut row. -/
def ForwardSevenClockJoin (globalTime cutTime : Nat) : Prop :=
  globalTime + 1 = cutTime + 7

/-- A separate missing obligation if a caller intends to split X8 into
zero or one. The source read does not promote this binary split to a fact. -/
def SelectedNinthBinaryBound
    (Context : Nat → Nat → (Nat → Nat) →
      Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat) → Prop) : Prop :=
  ∀ (globalTime cutTime L T Q : Nat) (d x w : Nat → Nat),
    FirstHitFrame globalTime L d →
    Context globalTime L d cutTime T Q x w →
    SameXProjection cutTime T Q x w →
    XPrefixEight x T →
    columnSum x T 8 = 0 ∨ columnSum x T 8 = 1

/-- The remaining one-arm requires its own complete-history contradiction.
The actual196 full5 endpoint only excludes zero; it supplies no proof here. -/
def ResidualOneHistoryExclusion
    (Context : Nat → Nat → (Nat → Nat) →
      Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat) → Prop) : Prop :=
  ∀ (globalTime cutTime L T Q : Nat) (d x w : Nat → Nat),
    FirstHitFrame globalTime L d →
    Context globalTime L d cutTime T Q x w →
    SameXProjection cutTime T Q x w →
    XPrefixEight x T →
    columnSum x T 8 = 1 →
    False

/-- Global closure is a separate obligation over all branches of the
existing complete frontier, including every unselected overflow case
and every other nongrowth-block length. -/
def CompleteFrontierExclusion : Prop :=
  ∀ (t L : Nat) (d : Nat → Nat),
    FirstHitFrame t L d →
    Direct196Nongrowth.OneNineClockFrontier.OneNineClockCases t L d →
    False

end P196.Direct196Nongrowth.Actual196XPrefixBridgeObligations
