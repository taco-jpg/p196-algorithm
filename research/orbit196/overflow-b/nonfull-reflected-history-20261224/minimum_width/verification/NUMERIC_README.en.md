> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/serotine13-nonfull-b-20261224/minimum_width/verification/NUMERIC_README.md). The [preserved original](NUMERIC_README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Nonfull B: verified suffix arithmetic

P196 remains unresolved. This result is the new finite arithmetic component of the minimum nonfull-width obstruction. The physical adapter and actual196 width theorem are separate obligations.

## Exact statement

`P196Research13.BNonfullSuffixNumeric.profile_no_suffix` starts with a bounded carry/delay port assignment in one of the twelve affine invariant rows. If one ordinary three-stage step emits the first suffix coefficient of its four-state B grammar state, the resulting ports cannot complete the original even-to-odd-to-even-to-even centre while emitting that state's second suffix coefficient.

The suffixes are exactly `[7,12]`, `[17,12]`, `[17,2]`, `[7,2]` in grammar states s00,s01,s11,s10. All three actual centre quotient/meeting constraints are retained in `Closes`. The intended physical consequence is exclusion of width `L=2*m+8`, after consuming the two fixed leading coefficients and the m grammar letters. No actual196 occurrence premise is assumed or proved in this numeric module.

## Proof

The twelve affine rows determine both delay digits from three binary carry inputs. Each row is checked using `decide +kernel` over precisely those inputs, the bounded source coefficient, and the four remaining binary carry inputs. A symbolic arithmetic lemma reconstructs every bounded row member from that finite representation, so the public theorem quantifies over arbitrary Nat-valued ports satisfying the stated bounds. There is no trusted native evaluation, axiom, sorry, or omitted finite state.

Independent source review checked all twelve rows against the original `BTwoOverflowObstruction.rows`, all four suffixes against `ZeroGapBSecond.suffix`, and every projected quotient/emission against the original physical transducer. It found no mathematical correction.

## Verification

Pinned Lean4.19.0, original8GiB address-space cap,1200s timeout. Strict compilation exited0 in28.910s; official same-object checker exited0 in16.772s; separate imported endpoint audit exited0 in7.964s. Source SHA2565e9aff1e0abe0f1def3b068ceed0133d89b19d8e9a7a95a4878205565a4690a3. Unchanged object SHA25610ef879d6ff2ff913e5f49fe9cf52d3c7f79f79a66cb7c639b301742de491c7b. The endpoint uses only `propext` and `Quot.sound`. The sole imported mathematical module is the already accepted `ZeroGapBSecond`, recovered with the A6/Gate12 dependency identity receipt. Exact commands and raw logs accompany this snapshot.

Initial attempts are preserved: broad enumeration was killed; direct omega exceeded its heartbeats; arithmetic3 was interrupted before completion; finite_rows1 had a missing explicit decidability instance and a record-equality elaboration error. The corrected proof adds an explicit decision instance for the centre conjunction and fixes the record equality. A first verification runner had a partial-P196-path shadowing error; exact failed logs are under path_failure1. A failed attempt or a path error is not mathematical acceptance.

The width2m+9 ordinary control is separately verified at614ddf4b4e67944e6c2e94d4f824e4036842e71a. It prevents a stronger generic width bound from the retained finite-history conditions alone. The actual196 minimum-width consumer and repaired upstream history dependencies continue. The source snapshot for that consumer remains preliminary. The generic probe is compiled with the suffix obstruction as an explicit theorem parameter, not an axiom; it does not establish an unconditional actual196 result. Checkpoint .lean.txt files are outside the active canonical catalog.
