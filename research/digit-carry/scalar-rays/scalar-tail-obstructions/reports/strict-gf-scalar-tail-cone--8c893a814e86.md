# Strict-GF scalar6/12 centered-tail spacetime cone obstruction

**Status:** exact conditional architecture exclusion, not a decimal Lychrel existence theorem or a proof about the literal 196 orbit. It excludes a permanent centered tail of at least three ordinary raw coefficients alternating 6 and 12 during a genuine strict F/G alternating clock, even when the exterior grows without bound and is nonperiodic.

The statement `Fusion196.ScalarPortCone.no_scalar_tail` uses the unchanged decimal local carry/emission equations, the true head port, actual paired-width growth/near-time width bounds, and the specified scalar tail. It does not assert that an arbitrary decimal trajectory satisfies those assumptions.

## Proof mechanism

- `ScalarPortCone.lean`: exact finite ordinary-column right-port language. Port code is `20*l + 10*h + d`, with delayed high digit zero on F. For orientation scalar6 on F, allowed physical ports are F `0`, G `14,33`; the opposite orientation uses F `30`, G `6,25`. The middle left-port gate holds if the right ports remain in this language for five consecutive clocks. The finite table is checked by ordinary Lean kernel reduction, not `native_decide`.
- A forbidden cut must therefore propagate one spatial column right within at most two clocks of its current time. The paired halfwidth grows at most one per four clocks under strict FG. The abstract finite cone theorem proves that a forbidden head cannot persist in that cone.
- `ScalarPortConePhysical.lean`: verifies the local-edge embedding in the original arithmetic, the true scalar-tail port good predicate, and the moving true-center/time-boundary argument. At least three ordinary scalar cells prevent the propagated cut from jumping past the interior into the true terminal. A sufficiently late starting head clock prevents a path from escaping through the initial time boundary. The actual exterior need not have a bounded cap or eventually periodic structure.

## Exact source receipts

- `ScalarPortCone.lean`: Git blob `cb5bc3837f24b8ffce0c4a0c5be652e000ee7ef6`.
- `ScalarPortConePhysical.lean`: Git blob `6547c9ae9491363c8683127b6a85735378cb3bc1`.

Both original bytes compiled with Lean 4.19.0 and warnings-as-errors and independently replayed with official `lean4checker`, exit 0. All reported axiom sets contain only standard `propext`, `Classical.choice`, and/or `Quot.sound`, or no axioms.

## Replay

From this directory with Lean 4.19.0 and official lean4checker in PATH:

```sh
LEAN_PATH=. lean -DwarningAsError=true -o ScalarPortCone.olean ScalarPortCone.lean
LEAN_PATH=. lean -DwarningAsError=true -o ScalarPortConePhysical.olean ScalarPortConePhysical.lean
LEAN_PATH=. lean4checker ScalarPortCone
LEAN_PATH=. lean4checker ScalarPortConePhysical
```

A variable-time contact that consumes the scalar stock and regenerates another stock, a different clock, a different scalar cycle, or a non-scalar body is not excluded.
