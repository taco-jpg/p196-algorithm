# U5Interface: Lean certificate for a previously conditional target

## Provenance and scope

This package formalizes the supplied reflected five-cell construction in
[agent411 Run425](https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-7123892921).
It reuses that clock and its selected cycle; it does not repeat the earlier
14,920-edge graph enumeration or claim the cycle as new mathematics.
[Run426](https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-7124968218)
tested a particular substituted prefix and found a clock mismatch. The direct
physical-root-to-U5 target remains a separate question.

The new deliverable is a kernel-checked finite certificate of the exact selected
interface, its explicit safety obligations, and one compatible first column.
A complete rooted exterior is still missing. The decimal conjecture is unresolved.

## Exact certified data

The initial periodic raw-coefficient band is `[17, 8, 17, 12, 12]`, with
reflection axis 2 modulo 5, odd parity, half-cap `[17]`, and midpoint pair
coefficient 8. The selected clock has 124 phases and 50 growth steps.

`P196.U5Interface.Basic` uses the existing ordinary normalization function
`Agent120.Neutral.norm`. For each phase it checks:

- five coefficients in `0..18`, with at least one coefficient different from 9;
- cyclic carry normalization and the reflected raw-coefficient symmetry;
- the physical lower carry, upper carry, and upper lag digit on growth;
- the next bulk row, reflection axis, parity, cap length, and counter gain;
- closure of the final frame to the first frame.

If `a` is the normalized periodic digit row, `c` its cyclic carry row, and `M`
the reflection axis, the supplied cut uses `c[0]` below and
`c[(M+1) mod 5]` above. The growth lag is `a[(M+1) mod 5]`. The next bulk is
`a[i] + a[(M+gamma-i) mod 5]`. The cap-length convention is
`3*(M+1-parity) mod 5`.

The checked total counter gain is five complete copies of the five-cell band
per half. This is finite interface arithmetic, not an asserted physical integer
return for arbitrary stock: the missing exterior must still be supplied and
the complete symbolic edges must pass the existing certificate checker.

## Safety obligations

The usual bulk witness fails at exactly these zero-based source phases:

```text
7, 20, 29, 35, 45, 55, 59, 61,
83, 92, 98, 100, 102, 111, 112, 120
```

Every listed phase is nongrowth. At each such phase, the candidate exterior
must supply a raw coefficient at least 10. The search encodes those conditions;
the final `medgeOK`/`mcycleOK` checks still enforce actual nonpalindromicity.

Separately, `first_column_ok` checks a positive 124-phase first-column witness
starting at coefficient 14, together with one choice of incoming upper carries.
It verifies the actual outer carry and leading-one growth recurrence. It asserts
neither uniqueness of those carries nor existence of the second column.

## Lean endpoints

The seven registered endpoints are `interface_ok`, `initial_data`, `total_gain`,
`clock_matches`, `exterior_guard_phases`, `exterior_guard_only_nongrowth`, and
`first_column_ok`, all in namespace `U5Interface`. Their proofs use
`decide +kernel`; no external solver result, native decision axiom, placeholder,
or additional mathematical axiom is assumed.

## Reproduction and acceptance gate

Supporting data and portable scripts are in
`calculation/new_structures/U5Interface/`. `u5_table.py` reconstructs only the
selected cycle. `prepare_interface_lean.py` writes the registered Lean module
from the concrete data. `root_sat.py` searches an explicitly specified exterior
width under the full physical carry equations and the 16 safety requirements.
It records `unknown` for a timeout, which establishes no exclusion.

`extract_u5.py` accepts only a complete `status="sat"` exterior. It independently
checks the physical digit equations, ports, lag, closure, and safety witnesses,
then emits concrete existing `MultiCounterJunction` states and edges. A proposed
integer becomes an accepted all-time result only after that complete emitted
certificate compiles, its axioms are audited, and independent kernel replay
passes. No complete exterior or such integer is included in this package.

## Verification and recorded search scope

The official repository gate passed on Lean 4.19.0: source policy, module build,
independent `lean4checker` replay, and endpoint axiom audit all succeeded. The
seven U5 endpoints use no axioms. Regeneration reproduced the audited Lean
source byte for byte; `verification.json` records its SHA-256 and gate receipt.

The separate exact width-24 search reached its 300-second limit and returned
`unknown`. Its precise parameters and operational statistics are recorded in
`u5_root_w24.json` to prevent repeating that cell. This is not an exclusion
certificate. The mathematical content of this publication is limited to the
seven registered Lean endpoints above.

## Five-cut search reduction

`P196.U5Interface.Cuts` reuses the certified table 和 the exact ordinary-column
relation. It kernel-checks the 620 transitions between five spatial cut positions
over 124 temporal phases. The cut at position `j` uses lower carry `c[j]`, upper
carry `c[(M+1-j) mod5]`, 和 growth lag `a[(M+1-j) mod5]`. A single chosen `j`
must be used consistently at every temporal phase.

The theorem `reachable_original_cut` proves that an existing positive-width
root path to cut `j` can be extended back to cut zero. For `j=0..4`, the required
padding lengths are `[0,4,3,2,1]`. Padding uses that phase's suffix `bulk[j:]`
when `j>0`; there is no padding when `j=0`. Thus a search may accept any one of
the five cuts, then extend its actual complete model to the original interface.
The root-path premise remains essential; this theorem supplies no such path.

Six additional cut endpoints are registered alongside the seven finite-table
endpoints. The four exact column-semantics modules are documented separately
in `reports/DecimalColumnEncoding.md`.
