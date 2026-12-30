> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/earlier011-second-column/DEPARTURE.md).

# The first high after a growing head of ten

## Verified departure

The source `P196/Direct196Nongrowth/GrowingTenDeparture.lean.in` is unchanged from `8e241927a1edc17dc55b1924b9bcdc2aece4bc81`. The import is the verified GrowingTenForward from `b196b3797925357c833e84da6a9dfa41b699c0bf`. Both theorems below are in `P196.Direct196Nongrowth.GrowingTenDeparture`.

* `initial_high` takes an arbitrary admissible R of width N with terminal carry 1. There exists j with 2j<N, R[j]≥10 and all previous coefficients 9. At every i≤j the forward carry is zero and the reflected carry is one. Existence follows by induction on the forward carry, the width bound by symmetry, and the nines by the reflected transition.
* `common_departure` takes admissible R,G of widths N,N+1 and an arbitrary E at the full next width. The assumptions are growth of R, both full active maps, and G starting [10,9,9]. For one common j≥3 with 2j<N, R[j]=E[j]=G[j]+10≥10. The preceding runs of nines start at 0,1,2 on R,G,E respectively. E starts [1,0]. The G forward and reflected carries at 1 through j are one and zero. No preceding clock or orbit realization is required.

For R→G the interior balance reads G[i]+10⌊R[i]/10⌋=R[i] on 1 through j. For G→E the corresponding equation reads E[i]+10⌊(G[i]+1)/10⌋=G[i]+10 on 2 through j. Their domains include the departure. Both refer to the same rows and index.

## Evidence

Use the layout in README and GROWING_TEN.md. Restore the sources by removing the final .in, and decompress prior objects at their displayed module paths. Export LEAN_PATH to that root. With Lean 4.19.0 and lean4checker at the same version run the following commands there.

```sh
python3 run.py GrowingTenDeparture compile 01
python3 run.py GrowingTenDeparture replay 01
python3 run.py GrowingTenDeparture audit 01
```

Start with an empty output log destination for each new check and retain the two dependency manifests in logs. The JSON files `logs/GrowingTenDeparture.{compile,replay,audit}.01.json` contain exact commands, hashes and output. These passed in 528.626, 21.325 and 2.402 seconds with immutable inputs. The object SHA-256 is `e1ccb69663a61ad139ec71fce22fe5b87ca462eaa627da474157a141ec8a12f2`. The imported audit applies each theorem to its full 4 or 11 binders. The first depends on propext and Quot.sound. The second also uses Classical.choice.

## The two nongrowing maps

The next two modules use precisely the same R,G,E and impose two additional complete active maps E→Q→D of width N+2. Both E and Q are admissible and have terminal carry zero. D has only low coefficients. All indices below start at zero.

The local theorem `GrowingTenExitGuard.last_nine_and_exit` uses only the bounds on D[j−1] and D[j]. It takes E starting [1,0], followed by nines up to a first high at j≥3. Then E and Q have zero forward and one reflected carry at j, with Q[j−1]=D[j−1]=9. Write f and k for the actual reflected carries on E and Q at j+1, respectively. The exact conclusion `ExitCases` is the following disjunction of necessary conditions.

| E[j] | Q[j] | D[j] | Additional restrictions |
| --- | --- | --- | --- |
| 14 | 9 | 9 | f=k=1 |
| 15 | 10+f | 2f+k | none |
| 16 | 12+f | 4+2f+k | none |
| 17 | 14 | 8+k | f=0 |

The theorem `GrowingTenExitGuard.guarded_common_exit` attaches these conditions to the first R high of `common_departure`. Thus R[j]=E[j] lies in 14 through 17, and G[j]=R[j]−10. The requested direct corollary `GrowingTenFourth.fourth` gives R[3] in {9,14,15,16,17}. These statements are necessary restrictions. They do not assert realization of any listed case on the 196 orbit.

The full namespace prefix is `P196.Direct196Nongrowth`. Under the same pinned Lean and checker setup, the six successful commands were

```sh
python3 run.py GrowingTenExitGuard compile 02
python3 run.py GrowingTenExitGuard replay 02
python3 run.py GrowingTenExitGuard audit 02
python3 run.py GrowingTenFourth compile 01
python3 run.py GrowingTenFourth replay 01
python3 run.py GrowingTenFourth audit 01
```

The matching JSON logs contain exact argv, source and object digests, timings, unchanged input checks and output. The three proofs use only propext, Classical.choice and Quot.sound. ExitCases uses no axioms. The imported audits apply all 19, 21 and 21 arguments respectively. Guard compile 01 left three reflexive inequalities open, retained in failures and logs. Attempt 02 closes them by equality. An earlier dependency wait ended before reaching the compiler. Each resumed check occupied one shared advisory slot. The two new objects are reproducible from these sources and logs without requiring a binary copy in the checkpoint. This proof packet stays outside the active build.
