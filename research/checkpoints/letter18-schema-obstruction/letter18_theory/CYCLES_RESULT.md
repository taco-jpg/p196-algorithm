# Arbitrary periodic pumps on letter 18 are stationary

`Fusion196.Loops.Letter18Cycles.closed_walk` proves the following exact
statement for the existing folded transducer and existing `Loops.walk`:

```lean
∀ s n ys ks,
  s.low ≤ 1 →
  walk s s (List.replicate (n+1) 18) ys ks = true →
  Stable s ∧
  ys = List.replicate (n+1) 18 ∧
  ks = List.replicate (n+1) 1
```

Here `Stable s` states that the low and high carries are both 1, the state
has started, and its delayed digit is -1 in the nongrowing branch or 9 in
the growing branch. The separate theorem `stable_fixed` gives
`nextState s 18 1 = s`. Thus every state visited on this closed walk is the
same fixed state, every output is 18, and every selected inward carry is 1.
The nominal period can be any positive natural number; no finite bound is
used.

`reachable_closed_walk` supplies the low-carry bound from an explicit legal
prefix walk beginning at `initial flag`. It reuses the previously verified
`Letter18Obstruction.walk_low_le_one`. No assertion is made that arbitrary
raw states are reachable.

## Proof mechanism

Every transition reading 18 sets the low carry to 1 when the previous low
carry is at most 1. It also sets `started = true` and determines the delay
from its target high carry. Since the walk is nonempty and closed, these
properties hold at its initial state. The first transition requires the
initial high carry to be 1. Therefore the initial state is stable.

On a walk reading only 18 and ending with high carry 1, every selected high
carry must be 1: if a following transition exists, that transition requires
its source high carry to be 1; at the final position this follows from the
endpoint. Starting at a stable state, each transition is consequently the
same self-loop and emits 18. This proves the exact output and carry lists.

## Significance and scope

The earlier `valid18_false` result ruled out all instances of the existing
single-state uniform-strip witness schema. This result also rules out
escaping that obstruction merely by replacing the self-loop with a longer
periodic transducer pump reading only 18: such a pump is already stationary
and has exactly the same all-18 output.

This is a statement about the transducer's pump cycles, not a statement that
letter 18 acts injectively in a hypothetical DFA. It neither decides P196
nor rules out an argument with a number of steps depending on the inserted
length or a materially different certificate method. Physical finite-run
persistence and width-shifting accounting are separate results and are not
reproved here.

## Verification

The new module `Letter18CycleObstruction.lean` imports the previously checked
`Letter18SchemaObstruction` object. It compiles under pinned Lean 4.19.0,
exits 0, and its new declarations pass same-object `lean4checker` replay.
All nine theorem endpoints were audited in `CyclesAudit.lean` and depend
only on `propext` and `Quot.sound`. The object digest is unchanged across
replay. No accepted dependency was replayed.

The exact commands, timings, source/object hashes, build result, checker
output, and axiom output are in `cycles.verification.json` and the
`cycles.*.log` files. One initial compile exposed three proof-script issues
(a redundant simplification, the explicit high-carry substitution, and
replicate-succ rewriting); these were repaired before the successful
recorded compile. No failed object is used as evidence.
