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
