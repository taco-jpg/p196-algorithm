# V3 neutral regeneration with an actual local realization

**LEAN-VERIFIED.** The known W20/V3 construction still needs a complete returning junction. This package proves a specific conditional neutral-regeneration chain, then supplies a literal junction whose original MovingWall edges realize that chain. The example fails later; it is not a returned cycle or a decimal Lychrel witness.

## Exact six-splice consequence

The backgrounds `B,U,V,C` and their actual decimal normalizations are imported from `V3JunctionClosure` and `V3JunctionTail`. For a natural phase `t` with `t % 6 = 1`, assume:

- `J 0 = A ++ [11,4,5]`.
- Normalizing `A` from the actual low inlet `mwcU 10 (B t) (U t)` has outgoing carry0.
- Each source `J i`, for `i<6`, has coefficients at most18.
- Six complete original splices hold, at phases `t+i` for `i=0,...,5`:

```lean
mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i)) =
  U (t+i+1) ++ (J (i+1) ++ V (t+i+1))
```

`neutral_branch_regenerates_thirteen` proves:

| Relative state | Phase modulo6 | Required suffix |
|---|---:|---|
| `J 0` | 1 | `[11,4,5]`, assumed |
| `J 1` | 2 | `[2,9,10]` |
| `J 2` | 3 | `[12,0]` |
| `J 3` | 4 | `[5,1]` |
| `J 4` | 5 | `[6]` |
| `J 5` | 0 | `[13]` |

The actual prefix carry entering `[12,0]` at phase3 and the actual prefix carry entering terminal6 at phase5 both equal1. They are conclusions, not selected ports. Terminal13 is reached after five transitions; the sixth edge is required because its phase0 right-boundary condition constrains that source.

`NeutralRegeneration.lean` proves the first three suffix transitions using the complete odd/even splice characterizations. The overflow step retains the actual first high-U digit from the normalization of the whole junction. It does not replace it with a free bit. `RegenerationChain.lean` combines these transitions with the original terminal recurrences and the sixth edge's terminal restriction. No symmetry, fixed width, or temporal-return assumption is imposed on the junctions.

## A literal realization, with its precise failure

`HandPatch.lean` contains ten literal width24 rows, beginning at absolute phase1 with:

```lean
(U 1).take 19 ++ [6,4,11,4,5]
```

`hand_patch_nine_edges` checks the original `mwedgeOK` predicate for the nine successive edges at phases1 through9. This includes the complete component equalities and original nonpalindrome guard; it does not merely check the suffix.

`hand_patch_regeneration` instantiates the general six-splice theorem using the first six accepted edges. The initial actual carry0 and source bounds are checked from the literal rows. Its two later carry1 conclusions therefore apply to an existing local chain. This resolves the local realizability obligation for this branch, without asserting a cycle.

The source at phase10 is `handJ 9` and ends in14. Since `10 % 6 = 4`, the original right-boundary condition permits only terminal1 or10. `hand_patch_phase10_no_splice` consequently rules out a splice from this exact source to **any** successor junction `K` in the same prescribed backgrounds. It does not exclude another source, another boundary format, or continuation of the ordinary integer orbit. No palindrome conclusion follows from this format failure.

## Attribution and remaining obligation

The general carry-gauge erasure mechanism is already the PAPER PROOF in `reports/periodic/packet-erasers/local-carry-gauge20k.md`, with a globally nonneutral version in `reports/dynamics/collision-fibres/carry-gauge-funnel.md`. The scoped terminal4/13 erasure is already formalized in `V3JunctionTail`; it is not rediscovered here. N28's `reports/periodic/packet-erasers/four-step-particle-eraser.md` uses the same rotating period-three bulk class, but its four-step particle cone explicitly excludes neutral9 and exceptional0/18. The present chain crosses9 and 0 and keeps its coupled actual carries.

The remaining construction obligation is to realize compatible upstream prefixes through subsequent complete splices and restore the whole junction after the required period. Neither a terminal value alone nor one accepted local chain supplies that return. There is no V3 peeling theorem, exhaustive width exclusion, solver census, or infinite-orbit claim in this package. Isolated prefix arithmetic whose original-splice bridge is unfinished is not included.

## Verification

The three modules compile under pinned Lean4.19.0 and independently replay with the version-matched `lean4checker`. The eight registered endpoint audits use only `propext`, `Classical.choice`, and `Quot.sound`. Verification uses one CPU/thread, an8GiB address-space cap, and a combined20-minute compile/replay limit per module. The literal control is checked by the Lean kernel; no solver or candidate enumeration supplies a premise. Source modules and endpoints are listed in `lean/registry.d/boundaries/v3-junctions/neutral-regeneration/V3NeutralRegeneration.json`.

The unmodified repository gate `python3 tools/verify.py --changed 0ff7bda56f708b2d48e0cd24aca3a1bc1a7482d5` ended with `ALL CHECKS PASSED`: three module builds, three official independent kernel replays, and all eight endpoint axiom audits. The run took78.804seconds on one CPU with an8GiB address-space cap; peak child RSS was641496KiB.
