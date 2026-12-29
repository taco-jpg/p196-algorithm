# A necessary image condition on the actual decimal orbit

This answers the physical reachability question raised by the [first-arrival obstruction](ARRIVAL.md). The 196 conjecture is open. Three modules compile and replay in pinned Lean 4.19.0. The new numeric results use the actual reverse-and-add orbit, independent of any conjectured DFA.

## Theorem

For **every** time t and every canonical decimal representation of the t-th iterate of 196 of width W at least twelve, let q(i) be the sum of the digits i places in from opposite ends, starting at zero. Then

```text
[q(0),...,q(7)] = [6,10,11,12,12,17,9,2]  implies  2 ≤ q(8) ≤ 12.
```

The [range proof](ImageFork.lean.in) is `Fusion196.Image.actual196_fork_range`. In particular it excludes the substituted prefix with ninth coefficient 15 at every such time and for every tail. In the absence of the seed hypothesis, the same bound holds for any positive seed after at least three applications at the specified width. For the rejected value 15, the first two reverse layers have unique **open prefixes**

```text
[6,10,11,12,12,17,9,2,15]
[3,5,5,16,5,18,14,0,17]
[1,12,12,7,12,18,16,9,18]
```

The last prefix admits no earlier prefix. Lean checks these exact lists in `two_layer_fork`. Open prefixes do not certify physical realizability. No sufficiency or attainability of the surviving values is claimed.

A separate [all-time exclusion](ImagePadding.lean.in) proves that when W is at least four, the two leading sums 1 and 0 force the third to be at least 9. Consequently neither entire padded family from the [reset exclusion](README.md) occurs on the orbit of 196. In fact every folded prefix beginning [1,0,0] is excluded. The checked theorems are `one_zero_orbit`, `no_padded_start` and `padded_aliases_unreachable`.

## Why the tests are sound

[ImagePrefix](ImagePrefix.lean.in) uses the existing `NormalizationBridge.edge_trace` directly. The test keeps the two carry bits, the delayed digit, and each row's actual overflow case. It reads a prefix of the **output** of reverse-and-add and enumerates compatible previous input prefixes. The interior boundary remains open. Thus deleting all possibilities excludes every physical completion, including completions with a different center or length. `previous` uses canonical digit uniqueness and the fact that width increases by at most one. `orbit_viable` iterates this argument for a positive seed when depth is at most elapsed time and prefix length plus depth is at most current width. `numeric196_width_bounds` removes the time assumption at the displayed widths.

The initial monolithic kernel evaluation exited 137. Its source and failure receipt are in the attempts directory. The accepted repair checks the eight rejected values separately, with no assumption about the rest. The exact compiler invocation was `lean -j2 -o MODULE.olean MODULE.lean`. Each new module was replayed by `lean4checker -v MODULE`. The three compiler logs and the replay log are preserved. Endpoint audits report only the standard axioms propext, Classical.choice and Quot.sound, or subsets. The original dependency hashes are in [dependencies.sha256](dependencies.sha256). This is standalone evidence, outside the active project build.

## Construction handoff

[filter528.dfa](filter528.dfa) is the concrete candidate for the guard product. It uses 30 states, start 0, 19 pair letters in increasing order and an eleven-bit terminal mask in the first column. State 9 rejects, state 1 accepts and both are absorbing. The [row data](ranges.json) give minimum pair counts 3, 11, 10, 9 for four forbidden families, respectively. The intermediate rows ensure that a forbidden successor with enough pairs has a forbidden predecessor. The pending exact table correspondence and forward-closure proof are distinct from the numeric results above. The guard by itself is unsafe. A separate learner must still supply an invariant satisfying the entire original checker.

Run the following from this directory. No network access is required once the predecessor modules have been built.

```sh
bash replay-image.sh quick
P196_LEAN_OBJECTS=/absolute/path/to/compiled/project CHECKER=/absolute/path/to/lean4checker bash replay-image.sh lean
python3 make_ranges.py | cmp - ranges.json
python3 emit_guard.py
```

The executable one-step image exploration and the distinct-prefix counts in ranges.json are diagnostics. They are separate from the kernel proofs of the exact implications. The emitter regenerates the two guard files. Follow the exact copied object and script instructions in [the first checkpoint](README.md).
