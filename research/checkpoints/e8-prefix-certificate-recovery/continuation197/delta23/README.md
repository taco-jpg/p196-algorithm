# Root197 checkpoint23 — original compact compatibility and three-lap synthesis

P196 remains **OPEN**. Accepted baseline remains the18 modules at CP14 `8c6255f3beb1d913cb77df5d99135885891593fb`. This checkpoint adds source-reviewed Lean adapters and exact oracle receipts. **No new source here has compiled in Lean.** No SAT answer is a formal exclusion.

## Original compatibility without a closing equality

`CompactCompatibility.lean` (`e47d141e040107ff1ae5e25ba75f746d5bb1d2fb`) derives `Rec0Rotation.compactRun_compatible_lap` from the same original80-step run with its compatibility flag true. Its target contains the actual returned core. It never assumes that core equals the input. An incoming original Lap supplies exact source bounds for `compactRun_actual_of_incoming_lap`. Independent review closed60 checks+16 findings.

## Three-lap Boolean consumer

`CompactThreeCheck.lean` (`df47faf337fea028afe77518b01d27af507e6cca`) calls the original `compactRun` three times. It requires all three flags and equality only after the third run. The endpoints `compactThreeCheck_trial` and `compactThreeCheck_seed` directly reuse the existing `trial_laps`, `trial_seed`, and `trial_actual`.

A passing input, with `u<=19`, therefore gives the existing positive ordinary Lychrel10 seed and exact240-step return for **every reserve q>=1**. No reserve-at-least240, symmetry, residue, or SAT premise is added. Root's independent review binds six whole sources and closes15 checks+12 findings. This is a conditional interface; there is no passing witness or literal196 entry theorem.

## Exact original residue adapters

Selected `CompactResidues.lean` source06 is `77d74a4b5db1dc5cb67ab5678bedc960e01717ad`. Its original source03, author record, four proof-only corrections, and independent113-check/20-finding peer are retained.

For u0 and half mass P, the exact original compatible lap gives P' =4P+6 mod9. A fixed return requires P%3=1. The third iterate of this residue map is the identity, so imposing that fixed-point condition on every three-lap cycle would remove valid search classes. Odd fixed cores additionally have full alternating sum4 mod11; the weighted half condition is2 mod11. Even symmetric cores already have alternating sum0, so no even-width mod11 filter is used.

The two private donor decisions, original Lean elaboration, and canonical dependency objects remain pending. Source review has not been promoted to kernel verification.

## Two original oracle terminals

| Input | Exact outcome | Meaning |
|---|---|---|
| n13/u0, three80-step laps, initial half mass0 or2 mod9 | MiniSat returned UNSAT after103886ms | Only this restricted instance; no formal UNSAT certificate |
| n24/u0, one80-step lap,12 mirrored coefficients, half sum1 mod3 | Allocation exception after339233ms in solve | UNKNOWN; unchanged asm.js core exhausted its fixed64MiB array |

The three-lap case excludes no cycles in fixed mass classes1/4/7. Both command/start/terminal triples and exact DIMACS inputs are present. The n24 error returned neither SAT nor UNSAT. There were zero model reads and zero new original Lean checker calls.

A separate, explicitly reserved n24 repair changes only bootstrap `Module.TOTAL_MEMORY` to256MiB, preserving all other solver bytes, wrapper, and DIMACS. Its source inverse, controls, command, start, and eventual receipt belong to subsequent evidence. The original64MiB outcome remains immutable.

## Verification custody

Original finite-joint session28510 and finite-width session53933 remain UNKNOWN with uncollected original receipts; neither may be reinvoked. The cf3→965, Core→964, d1→963, and Std-only arithmetic→962 first-entry holds remain unchanged. Manager acknowledgment21596 records the requested962 entry-or-UNENTERED disposition. Root's last local execution capability probe failed with HTTP502 before process creation.

The canonical coordination room is [issue506](https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8212905431). Question21597 asks native967 for the exact relationship between its checked projected four-phase exterior ray and the original T80 donor ports; a projected ray alone supplies no physical center.

This is an additive detached checkpoint over CP22 `6ca0ffadfa138ea798b476205115142205606cf5`. No branch, accepted object, workflow, or prior source was modified. `STATE.json` binds every added file by Git blob, SHA256, and byte length.
