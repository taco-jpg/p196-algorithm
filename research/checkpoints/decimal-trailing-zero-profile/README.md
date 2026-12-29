# Terminal zeros on actual decimal orbits

This inactive Lean checkpoint treats a decimal step from `x` to `y` where `y` has exactly `k ≥ 2` trailing zeros. The parent has canonical width `L`. Its pair sums are `q` and the child's are `r`, indexed from the outside starting at zero. The public namespace is `DecimalZeroProfile`. The decimal 196 problem remains open.

## Exact tests

* `exact_iff` in `Trailing.lean.in` gives the necessary and sufficient parent prefix. We have `k < L`, `q[0] = 10`, `q[1..k) = 9` and `q[k] ≠ 9`.
* `force` supplies growth to width `L+1` and one backward bit `b` through the entire strip. It forces `r[0] = 1`, `r[1] = b`, `r[i] + 9b = 9` for `2 ≤ i < k`, and `r[k] + 19b = q[k] + 10`. The low bit is 1 throughout the same run. If `b = 0`, the output has `r[k] ≥ 10` and the next addition cannot be palindromic.
* `Physical.lean.in` contains `physical_hit_iff`. The next addition gives a palindrome exactly when `q[k] ≥ 10` and every child pair with `k < i` and `2i ≤ L` has sum at most nine. Both canonical rows, the actual step and the identity of all active columns are retained.
* `complete_overlap` shows that `L ≤ 2k` implies `L = k+1`, `L` even, `y = 11·10^k` and a palindrome next. For `L = 2k+1`, `central_cut` gives the sole test `q[k] ≥ 10`. For `L = 2k+2`, `paired_cut` gives `10 ≤ q[k] ≤ 13`.
* `initial`, `advance` and `actual196` establish this physical invariant on the orbit starting at 196, including time zero. `actual196_hit_iff` joins each occurrence to time `t−1` and tests time `t+1`. The theorem makes no assertion that such an occurrence or the surviving hit conditions ever hold.

## Verification

The sole external project import is the unchanged `P196.Foundations.LychrelDigitSums`, Git blob `8a865176625283648a8a20dd2411ed77670eb0a2` at `24312e308a8bac32b6d3105f1531c98e688690c3`, SHA-256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`. Its reused object SHA-256 is `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. The exact Lean 4.19.0 toolchain reported commit `6caaee842e94`. This checkpoint has no active import, registry or build configuration change.

The two original compiler logs are `log/Trailing.03.compile.log` and `log/Physical.01.compile.log`. The same-object replay and imported type/axiom output are in the matching `.check.log` files. All 13 public declarations passed. Only `propext`, `Classical.choice` and `Quot.sound` appear. The initial-state proof uses only `propext` and `Quot.sound`. The object carriers are gzip-compressed with timestamps suppressed. Check their decompressed SHA-256 against the logs. The earlier failed tactic attempt and the shorter intermediate success are retained under `attempts/` and `log/`.

The following commands reproduce the proof checks in a clean scratch directory with `CHECKPOINT` set to this directory, `IMPORTS` pointing at the matching compiled provider root, and Lean 4.19.0 and the corresponding `lean4checker` on the path.

```sh
set -eu
mkdir -p obj
export LEAN_PATH="$PWD/obj:$IMPORTS" LEAN_NUM_THREADS=1
for m in Trailing Physical
do
  cp "$CHECKPOINT/$m.lean.in" "$m.lean"
  cp "$CHECKPOINT/${m}Audit.lean.in" "${m}Audit.lean"
  lean -j1 -o "obj/$m.olean" "$m.lean"
  lean4checker -v "$m"
  lean -j1 "${m}Audit.lean"
done
```

These are isolated module checks. Repository-wide acceptance, a safe all-time certificate and a decision of P196 remain outstanding.

## Zero-unit distance certificate

`ZeroRank.lean.in` imports the exact physical projection from [the 523 checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/49b1ec77ca9a44bd1fdcaa1dcdbe74ab3630a9f1/research/checkpoints/canonical-hit-phase-width). The unchanged providers `P196.HitPhaseWidth.PairBudget` and `P196.HitPhaseWidth.Physical` were reused read-only. Their object SHA-256 values are `81712b50f965253e329e3f97f6d44d81295a8d68e482e5038ea8d32c039f4196` and `0e77b8d4b2f4587ff49c598e3dab9c202ec637914cce88874c3561dbaa309a58`. Their original compiler receipts are [PairBudget](https://github.com/taco-jpg/p196-algorithm/blob/49b1ec77ca9a44bd1fdcaa1dcdbe74ab3630a9f1/research/checkpoints/canonical-hit-phase-width/logs/PairBudget-compile.json) and [Physical](https://github.com/taco-jpg/p196-algorithm/blob/49b1ec77ca9a44bd1fdcaa1dcdbe74ab3630a9f1/research/checkpoints/canonical-hit-phase-width/logs/Physical-compile.json). Put their root on `LEAN_PATH` for the new checks.

`check_distance` verifies the minimum-distance recurrence to the first pair sum 10 over 18·19 states and both choices of the inner carry. `distance_le` gives the one-edge inequality. `starts` checks values 8 and 13 at (1,0) and (1,1), plus selected offsets at which every path fails the projected hit test. Both table checks are axiom-free. The other two public proofs use propext and Quot.sound. The exact commands and output are preserved in `log/ZeroRank.01.*.log`. Include `ZeroRank` after `Physical` in the reproduction sequence.

## Work in progress

`ZeroWindow.lean.in` and `ZeroSharp.lean.in` are inactive candidate sources **pending** their compilation, kernel replay and axiom checks. The first seeks to transfer the finite rank and the two-column hit test to complete ordinary decimal representations. The second attempts to realize both proposed first-return times on explicit positive seeds. Only the earlier checked work above carries mathematical credit. All pending sources inherit the same Lean toolchain and external provider roots. The required build order is Trailing, Physical, ZeroRank, ZeroWindow, ZeroSharp.
