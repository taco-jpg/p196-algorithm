# Actual predecessors and the surviving V3 neutral branch

**LEAN-VERIFIED.** In the original fixed one-V-tile splice format, the phase1 suffix `[4,11,4,5]` has no bounded phase0 predecessor of any length. Combining this with the published eight-splice neutral-prefix contract forces its coefficient9 alternative whenever an actual predecessor is present. A separate complete-splice identity gives an explicit arbitrary-width entry into that surviving suffix.

The package also records the actual backward carry relations and exact prescribed-source diagnostics that led to this distinction. They remain scoped to their stated prefixes and branches. The stronger predecessor theorem changes the construction direction: changing an earlier coefficient cannot make the coefficient4 suffix recur in this fixed format.

## Arbitrary-length predecessor obstruction

For every `t % 6 = 0`, bounded coefficient list `J`, and list `D`, `no_phase0_predecessor_41145` proves

```lean
mwNextJ 10 (B t) (U t) J (V t) (C t) ≠
  U (t+1) ++ ((D ++ [4,11,4,5]) ++ V (t+1)).
```

There is no fixed source width, chosen inlet, or hypothesis on the earlier target prefix `D`. The proof uses the exact original even-splice equivalence, including the normalized high-U head.

Suppose such a splice existed. Length preservation first gives `J.length ≥ 4`, so write its last four coefficients as `[b,a,y,x]` and let `c` be the actual low carry from the preceding source prefix. The established phase0 terminal rules force `x∈{4,13}` and `y∈{1,10}`. The target's adjoining4 then forces `a∈{3,12}`; its11 forces `b∈{8,17}`. But the target's preceding4 is the sum of a nonnegative high-side digit and `(b+c)%10`. Since `c≤1`, that low-side digit is at least7, a contradiction. Every coefficient restriction and the index extraction are proved in Lean.

A closed cycle containing that phase1 suffix in the same one-tile format would require the forbidden predecessor. The theorem does not apply automatically to a different moving cut, a different number of emitted V tiles, or an unrestricted ordinary reverse-and-add orbit.

## Coefficient9 is forced, and an entry family is available

`neutral_predecessor_forces_nine` starts with an actual bounded phase0 predecessor of

```text
J0 = A ++ [a,11,4,5]
```

at phase1. It also retains the published contract's actual initial carry0 after `A++[a]`, eight bounded source rows, and eight complete original future splices. The earlier theorem gives `a∈{4,9}` and actual carry0 after `A`; the new predecessor obstruction removes4. The conclusion is

```text
a=9,     actual low carry after A = 0.
```

The future-chain hypotheses are necessary parts of this statement; the existence of a predecessor alone does not assert those future splices.

`phase0_nine_birth` supplies a separate positive entry identity. For every `t % 6 = 0` and every bounded prefix `A`,

```text
mwNextJ(t, A ++ [1,8,3,1,4])
  = U(t+1) ++ (nineBirthPrefix(t,A) ++ [9,11,4,5]) ++ V(t+1).
```

Here `mwNextJ(t,J)` abbreviates the full original operator with `B(t),U(t),V(t),C(t)`. The function `nineBirthPrefix` explicitly uses the source's actual normalization and actual high-U head. The result is a complete accepted raw splice, without an assumed left or right port equality. It establishes a realizing predecessor family for the surviving suffix; it does not supply the eight future splices or a return to that family.

## Stronger actual carry information from four splices

`phase1_pair_four_splices_exact` imports the earlier `V3NeutralPrefix.phase1_pair_four_splices` alternatives and extracts two more actual successor prefixes. For initial suffix `[v,5]`, let `e` be its actual preceding carry, `f` the actual preceding carry of the next suffix `[2v+e,10]`, and `g` the actual preceding carry of the following terminal coefficient. Four bounded complete splices force:

| `v` | `e` | Additional condition | Next terminal | Following terminal | `g` |
|---:|---:|---|---:|---:|---:|
| 2 | 0 | — | 5 | 10 | 0 |
| 4 | 1 | `f=0` | 0 | 1 | 1 |
| 6 | 1 | — | 5 | 10 | 0 |

The prefixes in these statements are extracted from the same actual rows. No new bound on the final target row or freely chosen carry is inserted.

## Backward conditions on the earlier coefficient4 construction

These conditional facts remain useful diagnostics of the earlier construction, even though its fixed-format return is now ruled out by the predecessor theorem.

For initial phase1 suffix `[c,6,4,11,4,5]`, with `c≥10`, ten bounded complete original splices force exactly the following necessary alternatives:

```text
c=10 with actual incoming carry1,
or c=15 with actual incoming carry0.
```

`high_predecessor_ten_splices` derives them by transporting the actual preceding coefficient through four phases, then applying the previously checked coupled carry constraints. It does not assert a realizing ten-splice chain for either alternative.

For a phase3 source ending `[5,3,12,12,0]` with actual preceding carry0, `five_prefix_eight_splices` derives:

| Splices after the phase3 source | Forced suffix |
|---|---|
| 1 | `[10,7,5,5,1]` |
| 2 | `[8,12,10,6]` |
| 3 | `[18,5,1,13]` |
| 4 | `[14,6,5]` |
| 5 | `[9,13,10]` |

The actual carries immediately before the displayed suffixes at offsets2 and 4 both equal1. These are consequences of the same eight complete splices, using the strengthened four-splice relation above.

For initial suffix `[d,15,6,4,11,4,5]`, write `α` for the actual incoming carry before `d`. Let `R` be the actual phase3 prefix before `[5,3,12,12,0]`. The two predecessor theorems distinguish its two possible carry values:

| Actual phase3 carry after `R` | Necessary choices for `d,α` |
|---:|---|
| 0 | `(d=1,α=0)`, `d=3`, `(d=5,α=1)`, `(d=7,α=1)`, or `(d=8,α=0)` |
| 1 | `(d=3,α=1)` or `d=8` |

Each row has ten bounded full-splice hypotheses and the stated actual phase3 decomposition. Four identical transport helpers are shared by import between these developments, rather than proved twice in the public package.

## Exact fixed-prefix diagnostics

The finite literal rows below are proof inputs for precise local failures and carry compatibility; their edge counts are not decimal survival records. All use the original `mwedgeOK`, followed by a theorem rejecting the next full splice for **every** proposed successor junction.

| Specified initial junction at phase1 | Exact diagnostic |
|---|---|
| `U(1).take18 ++ [13,6,4,11,4,5]` | Eight accepted edges; phase9 has actual whole-junction low exit1, violating its required odd port0. |
| `U(1).take18 ++ [15,6,4,11,4,5]` | Nine accepted edges; phase10 ends11, forbidden at that phase. |
| `U(1).take17 ++ [3,15,6,4,11,4,5]` | Nine accepted edges; phase5 required prefix carry1 is realized, but phase7's required1 is actually0; phase10 ends11. |
| `U(1).take17 ++ [8,15,6,4,11,4,5]` | Eleven accepted edges; phase12 ends18, forbidden at that phase. |

`fixed_prefix_high_no_ten_splices` combines the first backward condition with the actual inlet of `U(1).take18`: the only possible high coefficient is15, whose unique raw trajectory fails. Hence no ten-splice chain exists for that exact one-coefficient fixed-prefix family.

For `U(1).take17 ++ [d,15,6,4,11,4,5]`, the actual phase3 carry0 branch first forces `d=3`, then contradicts its unique raw trajectory. The complementary theorem `fixed_before_fifteen_forced_eight` covers **both** actual phase3 carry values and proves that any ten-splice chain from this fixed-prefix family must have `d=8`. The final literal row records what that prescribed source actually does. These arguments use raw-list append cancellation, never an assumption that numeric equality determines a coefficient list.

The arbitrary-prefix predecessor obstruction is stronger for deciding which suffix can belong to a closed fixed-format cycle. The fixed-prefix diagnostics do not exclude other prefixes, other suffixes, other moving cuts, or an ordinary decimal orbit after it leaves the proposed format.

## Verification and remaining obligation

Fifteen modules and twenty-seven registered endpoints compile with Lean4.19.0, pass independent version-matched kernel replay, and use only permitted axioms. The contributed source proofs received an independent semantic review; the strengthened four-splice theorem and the inverse obstruction also received separate reviews. The public adaptation changes imports/namespaces and shares four previously duplicated helpers. Its final sources are compiled and replayed afresh.

The package imports the published `V3JunctionTail`, `V3NeutralPrefix`, and `V3NeutralRegeneration` dependencies without copying their completed proofs. No solver, variant census, old-query restart, or extension of the excluded coefficient4 return branch was performed for this publication.

The unresolved constructive obligation is to realize a complete returning chain through the coefficient9 entry, or to close a different moving-interface construction. No returned72-cycle, decimal Lychrel witness, general decimal nonexistence result, or decision about196 is claimed.

The unmodified repository gate `python3 tools/verify.py --changed 38c1f27262894583226605c2af23f01b230e1dc9` ended with `ALL CHECKS PASSED`: fifteen module builds, fifteen fresh official independent kernel replays, and twenty-seven permitted-axiom endpoint audits. It took116.784seconds on one CPU with an8GiB address-space cap; peak child RSS was692028KiB. The intervening N76 coverage publication changed no proof dependency.
