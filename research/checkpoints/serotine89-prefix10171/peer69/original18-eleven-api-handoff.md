# Accepted original18 two-zero API handoff for researcher94

**All eleven original endpoints are now accepted in the finite gate:**
run `51669578784`, job `159718297261`, source candidate
`cf412718de9df90c42e6bda4fb53212f06ab368f`, Lean 4.19.0. The preserved
receipt records three strict compiles, three official same-object replays,
和 three imported type/axiom audits. All eleven printed axiom lists are
exactly `[propext, Classical.choice, Quot.sound]`. No accepted dependency
was recompiled or replayed.

This handoff reuses the existing
[researcher10 review](../../serotine69-twozero-20261224/reviews/two-zero-review-r10.md)
和 [researcher25 review](../../serotine69-twozero-20261224/reviews/two-zero-review-r25.md).
Their source hashes match the unchanged accepted sources. Their historical
pending-status notes are superseded by the actual gate receipt; their
mathematical reviews were not repeated.

The companion [original18-eleven-api.json](original18-eleven-api.json)
contains **every complete original source statement 和 every complete
actual imported printed type**, indexed by fully qualified theorem name,
with source/object/log hashes. No statement gap was found during this
extraction. The scope restrictions below are present in the accepted
statements, not missing proof obligations.

## Definitions needed to read the APIs

Every short module name below has the prefix
`P196.Actual196NongrowthAdjacency.`.

`TwoNongrowthPrefix.Prefix t` means exactly

```lean
t 0 = 2 ∧ ((t 1 = 12 ∧ t 2 = 2) ∨
  (t 1 = 14 ∧ t 2 = 4) ∨ (t 1 = 14 ∧ t 2 = 7))
```

`TwoNongrowthAncestry.CoarsePrefix t N` means exactly

```lean
3 ≤ N ∧ t 0 = 2 ∧ (t 1 = 12 ∨ t 1 = 14) ∧ t 2 ≤ 7
```

`TwoNongrowthPrefix.secondColumns t L` is
`nextColumns (nextColumns t L) L`. Its physical consumers explicitly
supply both zero terminal carries, so the two updates really share L.
The ancestry obstruction instead uses `iterPairs`, retaining the actual
width of every update. These `Prefix` definitions differ from
`DecimalPrefixObstruction.Prefix q L a b c`; keep their namespaces explicit
when both APIs are in scope.

## Eleven accepted endpoints

The table is a concise scope index. The companion JSON preserves the exact
full quantified types from the source 和 the accepted imported output.

| Module / endpoint | Accepted contract |
| --- | --- |
| `TwoNongrowthPrefix.double_prefix` | For the declared `Symbol`/`State` parameters, a in {8,17}, b in {1,10}, 和 six stated `Local` witnesses describing the same two layers force the original t triple to be (2,12,2), (2,14,4), or (2,14,7). This is the scalar API, without an ordinary-orbit assertion. |
| `TwoNongrowthPrefix.prefix_bounds` | `Prefix t` implies t0=2, t1 in {12,14}, 和 t2<=7. |
| `TwoNongrowthPrefix.two_nongrowth_prefix` | For `Admissible L t`, L>=3, the two literal zero carries, 和 `secondColumns t L` prefix 10,{8,17},{1,10}, conclude `Prefix t`. |
| `TwoNongrowthAncestry.coarse_prefix_inverse` | If an admissible q's actual next word at `nextWidth q L` has `CoarsePrefix`, then L>=3, its terminal carry is zero, q0=1, q1>=6, 和 q2<=3. |
| `TwoNongrowthAncestry.no_two_step_coarse_prefix` | For any `Admissible L q`, the actual `iterPairs q L 2` cannot have `CoarsePrefix` at its actual width. No zero-carry history or common ancestor width is assumed. |
| `TwoNongrowthAncestry.numeric_two_step_coarse_prefix_impossible` | For n>0, a full canonical representation of `orbit n 2` cannot have `CoarsePrefix`. |
| `TwoNongrowthAncestry.numeric_after_two_coarse_prefix_impossible` | For n>0 和 t>=2, a full canonical representation of `orbit n t` cannot have `CoarsePrefix`. |
| `TwoNongrowthBeforeNine.two_nongrowth_before_two_nines` | For admissible u, L>=3, literal clock 001, postgrowth outer coefficient 1, 和 postgrowth coefficients 1,2 both 9, conclude `Prefix u`. No future-palindrome premise is required by this raw adapter. |
| `TwoNongrowthBeforeNine.canonical_001000_prefix` | Given `Canonical n d L`, L>=3, the full literal 001000 history, a palindrome after six `step` applications, 和 the two postgrowth nine coefficients, conclude `Prefix (columnSum d L)`. |
| `TwoNongrowthBeforeNine.actual196_001000_prefix` | The same conditional prefix conclusion for a canonical representation of `orbit 196 t`, with the palindrome at exactly t+6. |
| `TwoNongrowthBeforeNine.actual196_001000_excludes_palindrome` | For every natural t, the canonical source, L>=3, all six literal carries 001000, 和 the two postgrowth nine coefficients imply `¬ Palindrome (orbit 196 (t+6))`. There is no t>=2 hypothesis on this final endpoint. |

### Principal consumer boundaries for94

`no_two_step_coarse_prefix` is the direct ancestry import required by the
existing history argument. It permits actual changing widths on the two
earlier updates; adding a nongrowth assumption would unnecessarily weaken
the accepted contract.

The final actual196 exclusion is conditional on **all** its displayed
premises. The two nines are pair coefficients at indices 1 和 2 of the
same postgrowth word after the first three updates, not an independently
selected word. With q0=`columnSum d L`, the first three source widths are
L,L,L; the three later source widths are L+1,L+1,L+1. The target palindrome
is at t+6. The original reviews document reuse of the existing finite
theorem for t<2. Dropping the two-nines condition would assert an
unrestricted 001000 exclusion that these endpoints do not establish.

## Supplemental explicit expected-type examples

**UNEXECUTED SUPPLEMENTAL EXAMPLES.** The completed gate already imported
all eleven endpoints 和 printed their complete types. Its generated
audits use `#check` 和 `#print axioms`, rather than explicit `example`
propositions. The following requested examples preserve every parameter
和 premise of the two key consumers. They are not additional acceptance
evidence, 和 no new run is needed merely to duplicate the completed type
inspection.

```lean
import P196.Actual196NongrowthAdjacency.TwoNongrowthBeforeNine

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.TwoNongrowthPrefix

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    ¬ P196.Actual196NongrowthAdjacency.TwoNongrowthAncestry.CoarsePrefix
      (iterPairs q L 2).2 (iterPairs q L 2).1 := by
  exact P196.Actual196NongrowthAdjacency.TwoNongrowthAncestry.no_two_step_coarse_prefix
    (q := q) (L := L) (ha := ha)

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthAncestry.no_two_step_coarse_prefix

example (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hz0 : carry (columnSum d L) L = 0)
    (hz1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hg : carry (secondColumns (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (secondColumns (columnSum d L) L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (secondColumns (columnSum d L) L) L)
      (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns
      (secondColumns (columnSum d L) L) L) (L+1)) (L+1)) (L+1) = 0)
    (h9 : ∀ (j : Nat), j < 2 →
      nextColumns (secondColumns (columnSum d L) L) L (j+1) = 9) :
    ¬ Palindrome (orbit 196 (t+6)) := by
  exact P196.Actual196NongrowthAdjacency.TwoNongrowthBeforeNine.actual196_001000_excludes_palindrome
    (t := t) (d := d) (L := L) (hcan := hcan) (hL := hL)
    (hz0 := hz0) (hz1 := hz1) (hg := hg)
    (h0 := h0) (h1 := h1) (h2 := h2) (h9 := h9)

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthBeforeNine.actual196_001000_excludes_palindrome
```

## Accepted evidence 和 exact reuse identities

[Original result receipt](../../serotine69-twozero-20261224/accepted-51669578784/result.json):
SHA256 `3b0cf1f5bf013bbb8a3eb95686906944da7c1c7f996ddbcd7f5cd96bd63f2b6e`.

| Module suffix | Original source SHA256 | Accepted object SHA256 |
| --- | --- | --- |
| `TwoNongrowthPrefix` | `53cdba87d9668b2469cde8a6fe5879a7a2dd3f353a20f8eacf203b5d7eb5ebc5` | `bd5b53bb893f62b3380a90e6320c80c9f089e07215b94326306e7666a244c82e` |
| `TwoNongrowthAncestry` | `acb56d6f788e1db2df2f1d4c3572fdf716f094f4dc7b6346a67a1a8c70ee4580` | `821a7474d63c717eb83feee2777f380f17f94ca757a70e1295368f6d19578f28` |
| `TwoNongrowthBeforeNine` | `7838798d356aeb271d65ccfdebca37c46f664eac31749b1dedb593af33f01f72` | `49128a47067dd5e136d5b4b8c320099d616fad33a505f98bf937123b7a609b47` |

Complete imported types:
[Prefix](../../serotine69-twozero-20261224/accepted-51669578784/01-TwoNongrowthPrefix/audit.stdout.log),
[Ancestry](../../serotine69-twozero-20261224/accepted-51669578784/02-TwoNongrowthAncestry/audit.stdout.log),
[BeforeNine](../../serotine69-twozero-20261224/accepted-51669578784/03-TwoNongrowthBeforeNine/audit.stdout.log).
Their hashes match the recorded audit receipts; each target's object hash
is identical across compile, replay, 和 imported audit.

Main integration is separate. This handoff changes no original source or
controller 和 launches no native process. Its acceptance claim comes from
the preserved actual run, not the supplemental examples or source review.
