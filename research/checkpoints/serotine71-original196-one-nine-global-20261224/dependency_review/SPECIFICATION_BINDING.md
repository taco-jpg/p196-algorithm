# Original decimal196 specification binding

**Specification binding: PASS. P196: UNRESOLVED.** This note binds the two new global equivalences to the exact ordinary decimal196 conjecture. It adds no theorem 和 claims no new native acceptance.

## Exact original source

- Module: `P196.Foundations.LychrelDigitSums`.
- Path: `lean/P196/Foundations/LychrelDigitSums.lean`.
- Immutable ref: `500368385ac4657915f2761e3ed9d6d275d07fff`.
- Git blob: `8a865176625283648a8a20dd2411ed77670eb0a2`.
- SHA256: `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`.
- Exact length: 218799 bytes. All three identities match the requested accepted source.

[Exact Foundation source](https://github.com/taco-jpg/p196-algorithm/blob/500368385ac4657915f2761e3ed9d6d275d07fff/lean/P196/Foundations/LychrelDigitSums.lean)

## Proposition bound to both endpoints

The original declarations are in namespace `Lychrel196`:

```lean
def reverse10 (n : Nat) : Nat := reverseFuel n n 0
def Palindrome (n : Nat) : Prop := reverse10 n = n
def step (n : Nat) : Nat := n + reverse10 n
def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => step (orbit n k)
def IsLychrel (n : Nat) : Prop :=
  ∀ k : Nat, ¬ Palindrome (orbit n k)
def Decimal196Conjecture : Prop := IsLychrel 196
```

Thus the original proposition unfolds to

```lean
∀ k : Nat,
  ¬ (Lychrel196.reverse10 (Lychrel196.orbit 196 k) =
      Lychrel196.orbit 196 k)
```

Both `Direct196Nongrowth.OneNineEntryFrontier.not_conjecture_iff_one_nine_entry_frontier` 和 `Direct196Nongrowth.OneNineClockFrontier.not_conjecture_iff_one_nine_clock_frontier` retain the negation of this proposition as their left side. Their right sides retain an actual first-hit witness from 196, including the no-earlier-palindrome condition 和 the exact palindrome at time t+1. Neither equivalence establishes that its left or right side holds.

## Decimal semantics

`reverseAux` consumes n%10, replaces n by n/10, 和 updates the accumulator to 10*acc+n%10 until n=0. The original `reverseFuel_correct` theorem proves that any fuel at least n gives this same result. With fuel=n, the executable `reverse10` therefore cannot stop early. Reversed leading zeros disappear as ordinary integer zeros; the existing source theorem `reverse_examples` includes 1200→21 和 196→691.

Time 0 is included. Every natural time is quantified, with one ordinary reverse-add addition per successor time. The seed is exactly 196. `Decimal196Conjecture` is a definition of the open proposition, with no axiom asserting it. It is distinct from the separately defined existence proposition for an arbitrary Lychrel seed.

The same source supplies the numeric interfaces used by the frontier proofs: `DecimalDigits.Canonical` fixes bounded base 10 digits, positive leading digit, 和 exact positional value; `reverse10_value` identifies positional reflection with ordinary reversal; `palindrome_value_iff` identifies numerical palindromicity with canonical digit symmetry; `step_value` includes the terminal carry at place 10^L; `FoldedDecimal.representation_next` returns a canonical representation of the actual `Lychrel196.step n` with all physical output coefficients.

## Checked dependency paths

Every edge below was read from an exact source import declaration.

Entry equivalence:

```
P196.Direct196Nongrowth.OneNineEntryFrontier
  → P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth
  → P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary
  → P196.Actual196NongrowthAdjacency.Incoming1000Prefix
  → P196.Actual196NongrowthAdjacency.Profiles
  → P196.Foundations.LychrelDigitSums
```

Clock equivalence:

```
P196.Direct196Nongrowth.OneNineClockFrontier
  → P196.Direct196Nongrowth.ThreeEntryEarlierGrowth
  → P196.Actual196NongrowthAdjacency.OneNineGrowthHead
  → P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
  → P196.Foundations.LychrelDigitSums
```

The additional edge-source Git blobs are recorded in SPECIFICATION_BINDING.json. The parent handles exact accepted object/provenance binding in the later gate. This note performed source reads 和 identity checks only: no new Lean theorem, no reproof, no native execution, 和 no alteration of the original proposition.
