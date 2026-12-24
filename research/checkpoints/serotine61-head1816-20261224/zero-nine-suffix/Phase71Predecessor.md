# Exact phase71 predecessor obstruction

Status: **complete Lean source; compilation 和 official replay pending**.

The target is the single saved word

```text
u72 = [5,8,1,8,3,9,1,1,4].
```

`Phase71Predecessor.lean.txt` proves two proposed endpoints:

```lean
phase71_predecessor_unique (P : List Nat)
  (h : Accept (tableFrame 71) P u72) : P = candidate71

no_phase71_predecessor (P : List Nat) :
  ¬ Accept (tableFrame 71) P u72
```

## Actual argument

The phase71 prefix guard forces the actual complete reverse exit to1. The
accepted-length theorem makes the source length9. `odd_window` writes the full
window as its aligned nine-cell output followed by its actual terminal digit,
which is10 or11 according to the actual low exit. Taking exactly nine cells
therefore gives `aligned P 0 0 = u72` without discarding any source cell or
assuming any unrelated carry value.

The old accepted `nonnine_cell_unique` theorem forces eight of the nine source
cells. The single neutral output9 occurs with low inlet1 和 reverse exit1;
the old `neutral_cell` classification rules out a neutral hold in that state
和 forces the14 tile. Each peel retains the actual remaining source suffix
和 its reverse carry.

| Output | Low inlet | Reverse exit | Forced source | Remaining reverse carry | Next low inlet |
|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 1 | 12 | 1 | 1 |
| 8 | 1 | 1 | 13 | 1 | 1 |
| 1 | 1 | 1 | 10 | 0 | 1 |
| 8 | 1 | 0 | 3 | 1 | 0 |
| 3 | 0 | 1 | 11 | 1 | 1 |
| 9 | 1 | 1 | 14 | 0 | 1 |
| 1 | 1 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 0 | 1 | 0 |
| 4 | 0 | 1 | 12 | 0 | 1 |

The resulting source is exactly the already saved
`candidate71 = [12,13,10,3,11,14,0,0,12]`. The final theorem invokes the existing
draft `candidate71_not_accepted`; it does not repeat its literal rejection.

## Scope 和 verification gap

This excludes extension of the **exact saved width9 physical witness** through
phase71, conditional on the source passing its gate. It does not exclude all
histories returning the prefix `[18,16,0,9,0]`, all width9 words, or `First228`
globally. The already saved four closing edges remain a separate positive
physical witness when verified.

No search, scalar census, transition query, or local Lean process was run for
this argument. The accepted scalar classification theorems are reused directly.
The new source contains no placeholders. Its three private helpers, two public
endpoints, 和 its pending `Phase71Candidate` dependency still need actual hosted
elaboration, imported axiom audit, 和 official same-object replay. The manifest
pins the new source, pending source dependencies, 和 accepted library pairs.
