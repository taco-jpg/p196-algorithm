# The uniform-loop witness schema cannot handle letter 18

## Exact result

`Fusion196.Loops.Letter18Obstruction.check18_false` proves that for every
strip `a` and every finite list `ts` of the existing witnesses,

```lean
a.letter = 18 → Fusion196.Loops.check a ts = false
```

Consequently, `Fusion196.Loops.Letter18Obstruction.valid18_false` proves

```lean
∀ u : Fusion196.Loops.Trial, Fusion196.Loops.valid 18 u = false
```

The quantifiers include every finite prefix, suffix, terminal center, pair of
padding counts, overflow flag, path witness, and finite chain length admitted
by the existing `Trial`/`legal`/`check` definitions. No search bound occurs.

## Why the proof works

The prefix walk starts at an actual initial transducer state, whose low carry
is zero. Legal transitions preserve the bound `low ≤ 1`. At a self-loop with
input 18, the equations

```text
low  = floor((18 + low) / 10)
high = floor((18 + high) / 10)
```

and the carry bounds force both carries to equal 1. In the overflow branch,
the delayed digit is `(18 + 1) mod 10 = 9`; in the nongrowing branch, the two
emitted digits are also 9. Thus the repeated letter remains 18 after every
legal transfer. The final low-word checker requires its repeated letter to
stay in monitor state `m1`, which 18 cannot do.

The reachable-prefix hypothesis matters. An unrestricted raw state with
low carry 2 can satisfy the self-loop equation and emit 9. The proof does
not silently assume all raw states are physical: `walk_low_le_one` derives
the carry bound from the actual prefix check.

## Scope

This is an impossibility result for the current uniform self-loop witness
schema. It explains why adding an eighteenth analogous case to `Letters.lean`
cannot work. It does not establish that letter 18 acts injectively in a
passing DFA; it does not exclude a different witness schema, an argument
whose number of transitions depends on the inserted length, or another
method for excluding finite DFA certificates. P196 remains unresolved.

## Verification

Only the new module was compiled and replayed. Existing imports came from
the accepted object directory attached to project commit
`f1d2d0652ef37710a2e66907bc3f922884cc043e`.

- Lean version: 4.19.0, compiler commit `6caaee842e94`.
- Compilation exited 0 in approximately 0.95 seconds. The original tool
  output and command are recorded in `verification.json` under
  `first_compile_tool_receipt`.
- `lean4checker -v Letter18SchemaObstruction` exited 0 and reported only
  `replaying Letter18SchemaObstruction`.
- The `.olean` digest remained unchanged before and after replay.
- The separate `Audit.lean` printed axioms for all six new theorems; each
  reported only `propext` and `Quot.sound`.
- No accepted dependency was recompiled or replayed by this subtask.
- No `sorry`, `admit`, custom axiom, `native_decide`, or kernel-bypassing
  metaprogramming appears in the new source.

This is a standalone incremental verification record. Full repository
catalog integration and the canonical changed-source gate are separate.
