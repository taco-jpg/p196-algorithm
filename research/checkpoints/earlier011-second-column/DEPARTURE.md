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

## Pending

GrowingTenExitGuard and GrowingTenFourth remain source-only. Their target is that when E and Q each have terminal carry zero, the corresponding full maps hold and D is all low, the same departure can have only R[j] in 14 through 17. The dependency wait of 125 seconds before the original guard attempt ended before starting Lean. Follow-up verification uses one shared lock per check. There is no claim of a P196 resolution or an active registry change.
