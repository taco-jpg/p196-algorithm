import P196.Direct196Nongrowth.IncomingEntryFrontier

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
