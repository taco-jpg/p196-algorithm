# Nongrowing-nine: global depth induction and exact full-history language

## Status

The requested Front/Guard continuation is verified with the original Lean 4.19.0 definitions. This checkpoint adds **50 checked public theorem endpoints** in Front, Guard, Depth, Reachability and Safety. The nine previously checked GrowthList endpoints were recovered and checked again. Every one of the 59 imported type and axiom audits passed; the only axioms appearing are subsets of `propext`, `Classical.choice` and `Quot.sound`. Strict compilation and same-object `lean4checker` replay passed for all six modules.

**The all-time width/depth invariant is proved. Decimal 196 remains undecided.** Safety of the retained language is a separate mathematical obligation. This checkpoint proves its exact relation to the original conjecture and gives a checked counterexample to the depth-zero safety claim.

Original checked packet: `776654828a0dbe96889432ada09ff49da285c555`. Released handoff: `ebc030ea7511884eea94001c15931d2b792987a0`. Original project source base: `24312e308a8bac32b6d3105f1531c98e688690c3`. The immutable source, dependency hashes, commands and actual logs are recorded in `depth-verification.json` and `logs/`. These are standalone inactive `.lean.in` snapshots. No whole-repository build or canonical integration is claimed.

## The exact state being tracked

`Agent119.EightFamilies.V t` is the original pair `(width, pair-sum row)` produced by `iterPairs q196 3 t`. The existing `V_rep` theorem supplies a canonical decimal digit representation of the literal integer `orbit 196 t` whose complete pair sums agree with this row at every active column.

`WordEq W q r` means equality at every index strictly below W. No equality of inactive tails is assumed. Exact reachability below concerns the complete active pair-sum row; the theorem does not identify every possible digit splitting of that row with the same ordinary input integer.

The arithmetic ground predicate is the one in the handoff. Its tests apply to `value q W`, the sum of the row coefficients weighted by powers of ten. On an actual pair-sum row, that value is the **next** ordinary iterate. The checked `image_value` lemma transports it by the original reverse-and-add operation.

## The four depth obligations

All theorem names below are in `P196.Direct196Inverse`.

| Obligation | Checked theorem | Exact conclusion |
| --- | --- | --- |
| Seed at every depth | `seed_all_depth` | `Keep d 3 q196` for every natural d |
| Flat preservation | `keep_flat` | `Keep d W q` and original `Parent W q r` imply `Keep d W r` |
| Growth lifts depth | `keep_growth` | `Keep d W q`, original `Image q r W (W+1)` and actual `carry q W = 1` imply `Keep (d+1) (W+1) r` |
| Depth antitonicity | `keep_depth_antitone` | `d <= e` and `Keep e W q` imply `Keep d W q` |

The predecessor-depth proof first establishes `keep_depth_pred`. At depth zero the original residue invariant makes the entry of a growing edge a valid ground row. At higher depth, the previous-width witness loses one history level. `front_map` then carries the implication through the complete flat segment. This handles arbitrary admissible widths and rows.

The historical Front draft compiles unchanged. Guard needs the documented argument-order repair to `AstraModular.even_symmetric_value_dvd11`: the parity argument precedes symmetry. Its definitions are unchanged. Both the original handoff source and the checked source are retained.

## The all-time schedule theorem

For a function `depth : Nat -> Nat`, define

    DepthSchedule depth :=
      forall W, 3 <= W -> depth (W+1) <= depth W + 1.

Only widths at least three can occur in this language. Decreases in requested depth are allowed.

`schedule_image` proves that **every** original physical edge preserves the scheduled language:

    Keep (depth W) W q -> Image q r W L -> Keep (depth L) L r.

A flat edge has L=W and uses `keep_flat`. A growing edge has L=W+1, raises the available depth by one, and then applies depth antitonicity to the requested successor depth. The width and carry alternatives come from the actual admissible row, not an independent choice of ports.

`schedule_next` specializes this result to the original `nextWidth` and `nextColumns` functions. Starting with the exact seed gives

    actual_schedule :
      DepthSchedule depth ->
      forall t, Keep (depth (V t).1) (V t).1 (V t).2.

The executable version `actual_schedule_boolean` proves that the original nested `keepB` test returns true on that same row at every natural time. There is no finite time bound, width cutoff, first-palindrome assumption, or unproved reachability premise in this theorem.

Both constant schedules and `depth W = W-3` satisfy the condition. `actual_full_history` supplies the latter instance.

## Saturation at W-3 is exact

Define the actual-row predicate by

    Actual W q :=
      exists t, (V t).1 = W and WordEq W (V t).2 q.

The stronger checked theorem is

    keep_exact_iff (cover : W-3 <= d) :
      Keep d W q <-> Actual W q.

Each recursively inspected growth edge reduces the width by one. Once the requested depth covers W-3 such edges, an accepted history must reach width three. At width three the ground and entry predicates can start only at the exact seed. Flat saturation preserves actual reachability through every intervening row. This proves `keep_implies_actual`; the converse follows from actual-orbit membership and `keep_respects`.

Consequences:

* `full_history_exact`: `Keep (W-3) W q <-> Actual W q`.
* `full_history_boolean_exact`: `keepB (W-3) W q = true <-> Actual W q`.
* `depth_saturation`: increasing depth beyond W-3 leaves the accepted language unchanged.
* `all_depth_exact`: membership at every finite depth is equivalent to actual pair-row reachability.

The exact-seed stopping case also proves `actual_all_depth`: every actual row passes **every** finite depth. Consequently `actual_arbitrary_depth` gives actual-orbit membership for any depth function, even without the slope condition. The slope condition remains a sufficient condition for the stronger language-closure theorem `schedule_image`, which applies to all accepted candidate rows.

## What safety would have to prove

`ScheduleSafe depth` is the explicit assertion

    forall W q, Keep (depth W) W q -> not (BadWord W q).

The original `BadWord` is the disjunction of the all-low pattern and the head-eleven zero/eleven pattern. `actual_bad_iff_next_palindrome` proves, using the original canonical digit representation and `step_palindrome_iff`,

    BadWord (V t).1 (V t).2 <-> Palindrome (orbit 196 (t+1)).

`schedule_safety_implies_lychrel` therefore produces `IsLychrel 196` from an actual proof of `ScheduleSafe depth`. The initial value 196 is separately checked nonpalindromic.

At saturated depth, the condition is exact:

    full_history_safe_iff :
      ScheduleSafe (fun W => W-3) <-> IsLychrel 196.

This equivalence identifies the remaining obligation without asserting it. The depth induction proves closure and membership; it has not proved the required exclusion of `BadWord`.

The checked `zero_depth_not_safe` gives a concrete limitation. The width-four row with every coefficient equal to 1 is admissible, has weighted value 1111, passes the nonzero-modulo-three and eleven-divisibility ground tests, and satisfies the all-low bad pattern. Thus the constant-zero depth language is closed and contains the actual orbit, but it is not safe.

## Verification and reproduction

The audit contains 50 newly checked endpoints and nine recovered GrowthList endpoints. Per-module exact source/object SHA-256 values and the actual compiler/replay commands are in `depth-verification.json`. `logs/audit.log` records the full imported theorem signatures and axiom lists; `logs/axiom_audit.json` confirms all 59 expected names, with no missing audit and no unpermitted axiom.

The successful command pattern was:

```bash
lean -j1 -s131072 -D Elab.async=false -D warningAsError=true \
  -o P196/Direct196Inverse/MODULE.olean P196/Direct196Inverse/MODULE.lean
lean4checker P196.Direct196Inverse.MODULE
lean -j1 -D Elab.async=false -D warningAsError=true Audit.lean
```

Order: GrowthList, Front, Guard, Depth, Reachability, Safety. The checked original provider closure is listed with source Git blob, source SHA-256 and actual object SHA-256 in the manifest. The additional original EightFamilies source and its three imports were matched against the pinned project source. The original Foundation object matches SHA-256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`.

With `lean` and `lean4checker` on PATH, run:

```bash
python3 reproduce_depth.py /absolute/path/to/provider-root --output /absolute/path/to/fresh-output
```

The script checks the compiler version, provider-object identities and source hashes before running the six compiles, six same-object replays and the imported audit. `--verify-inputs-only` performs the identity checks without a new proof run.

Original failed attempts are separate under `attempts/`. These include missing-provider and checker-PATH failures, the two schedule beta-reduction elaboration failures, and the counterexample proof's initial free-variable `decide` errors. The workspace filled during an initial evidence-copy operation; the packet was moved to available temporary storage and every copied file was hash-checked. No result is inferred from that failed operation. Current checked sources contain no `sorry`, `admit`, `native_decide`, or new axiom declaration.
