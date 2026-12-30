# Coupled prefix conditions for V3 neutral regeneration

## Current continuation status

[V3BackwardCompatibility](../../bands/three-cell-junctions/actual-predecessors-and-neutral-branch.md) subsequently proves `no_phase0_predecessor_41145`: no bounded phase0 source of any length reaches a phase1 suffix `[4,11,4,5]` in the original one-V-tile splice format. The coefficient4 source-return route below is therefore excluded in that format. Its conditional carry theorems and finite HandPatch instance remain valid. With an actual predecessor plus the eight-splice contract, coefficient9 is forced; `phase0_nine_birth` supplies an entry into that suffix, while a complete source-compatible return remains open.

## Historical construction direction

**LEAN-VERIFIED.** The realized neutral branch in `V3NeutralRegeneration` still needs a source prefix that restores the whole junction. This package derives its upstream conditions from complete original MovingWall splices. It connects the coefficient equations to the actual carries of the same evolving junctions, then specializes them to the `[6,4,11,4,5]` construction branch.

## Eight-splice compatibility

Let `t % 6 = 1` and let the initial junction be `A ++ [a,11,4,5]`. Assume its actual carry after `A ++ [a]`, starting from `mwcU 10 (B t) (U t)`, equals0. Assume bounded source coefficients (`≤18`) and eight complete original splices at phases `t+i`, for `i<8`:

```lean
mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i)) =
  U (t+i+1) ++ (J (i+1) ++ V (t+i+1))
```

`neutral_prefix_compatibility` proves `a=4` or `a=9`, actual carry after `A` equal0, and the following exact suffixes:

| Relative row | Suffix |
|---|---|
| `J 1` | `[9,2,9,10]` |
| `J 2` | `[12,12,0]` |
| `J 3` | `[5,5,1]` |
| `J 4` | `[10,6]` |
| `J 5` | `[1,13]` |

The actual carries immediately before these displayed suffixes in rows1,2,4 equal1,0,1 respectively. Those values are derived from the complete splices, not inserted as additional assumptions. The proof uses the sixth through eighth splices to constrain the regenerated phase0 penultimate coefficient, then propagates that requirement backward through the actual normalization formulas. There is no fixed junction width or prescribed later return.

`hand_patch_prefix_compatibility` instantiates this theorem without hypotheses on the already published `handJ`: its first eight accepted edges, actual initial carry, and literal source bounds supply all premises. The published hand patch still fails at phase10. This concrete instance establishes the eight-splice theorem's local realizability; it is not an instance of the ten-splice theorem below.

## A complete six-phase transport constrained by ten splices

`neutral_ten_splice_compatibility` starts with `A ++ [b,a,11,4,5]`, actual carry after `A ++ [b,a]` equal0, bounded sources for `i<10`, and ten complete original splices. It extracts actual prefixes `A1,...,A7` from the same rows. Write `ei` for the normalization carry after the corresponding prefix at its actual absolute phase. In particular `e0` is the carry after the original `A`.

The exact transported coefficients are:

```text
b1 = (b+e0)%10 + (b+a/9)%10
r  = b1%10
r2 = (r+e2)%10 + (r+1)%10
s  = 5 + (r2+e3)/10 + r2%10
u  = (s+e4)%10 + (s+1)%10
v  = 1 + (u+e5)/10 + u%10
```

Here `/` is natural-number division. The theorem first derives `a∈{4,9}` and the actual intermediate carry requirements. It then proves:

| Relative row | Exact suffix |
|---|---|
| `J 1` | `[b1,9,2,9,10]` |
| `J 2` | `[r,12,12,0]` |
| `J 3` | `[r2,5,5,1]` |
| `J 4` | `[s,10,6]` |
| `J 5` | `[u,1,13]` |
| `J 6` | `[v,5]` |
| `J 7` | `[2*v+e6,10]` |

The four complete splices beginning at `J 6` force one of exactly three necessary alternatives:

| `v` | Actual `e6` | Further condition |
|---:|---:|---|
| 2 | 0 | No additional `e7` conclusion here |
| 4 | 1 | Actual `e7=0` |
| 6 | 1 | No additional `e7` conclusion here |

This is a necessary compatibility relation. The table does not assert that every alternative has a realizing junction. Every carry remains a `norm` output of an extracted prefix, including carries that this conclusion does not fix. The even-step formulas retain the original normalized high-U digit and complete boundary words.

## The `[6,4]` branch

For initial suffix `[6,4,11,4,5]`, `six_four_coupled_carries` simplifies the transport and proves:

```text
e4 = 0
e0 + e2 ≤ 1
e6 = e0 + e2
e2 = 1 → e7 = 0
J 6 = A6 ++ [2 + 4*e0 + 2*e2, 5]
```

The other displayed row identities are also included in its Lean statement. In particular the next phase1 neighbor cannot be repaired by selecting one late carry while ignoring the earlier carries and their coefficient changes.

Historical proposed obligation (retained): The unresolved construction problem is to realize these correlated conditions through actual prefixes and reproduce a complete source junction.

The later predecessor exclusion above rules out that source return for the exact coefficient4 suffix in the original one-V-tile format. It does not invalidate the conditional ten-splice theorem or exclude a different suffix or moving-cut representation.

## Proof dependencies and verification

The package imports the published `V3JunctionTail` odd/even splice equivalences and `V3NeutralRegeneration` chain; it copies none of their proof sources. The earlier carry-gauge mechanisms remain attributed in those reports. `Arithmetic` supplies bounded coefficient facts, `Compatibility` connects them to eight original splices, `ForwardTailCompatibility` proves the four-splice alternatives, `SixPhasePrefix` proves six exact suffix transports, `TenSpliceCompatibility` combines them, `SixFourBranch` specializes the result, and `HandInstance` supplies the existing concrete eight-splice realization.

Seven modules and twenty registered endpoints are checked with pinned Lean4.19.0, independent version-matched kernel replay, and permitted-axiom audits. Verification uses one CPU/thread and an8GiB address-space cap. No solver, enumeration of candidate junctions, arbitrary carry stream, or additional literal candidate supplies a premise.

The package supplies no ten-splice instance, invariant finite domain, returned72-cycle, decimal Lychrel witness, unrestricted-orbit exclusion, or decision about196. The complete original-junction return remains open.

The unmodified repository gate `python3 tools/verify.py --changed 5eb3697c77f387aa4a30dee572eb99632a9651fa` ended with `ALL CHECKS PASSED`: seven builds, seven official independent kernel replays, and twenty permitted-axiom endpoint audits. It took62.762seconds on one CPU with an8GiB address-space cap; peak child RSS was543028KiB. The six original proof modules and complete mathematical scope passed a separate semantic review; the concrete instance received an independent second review.
