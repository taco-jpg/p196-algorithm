# W23 modulo-11 supplement preparation

Status: candidate-generator preparation; not activated. No solver was invoked.

## Mathematical basis

The existing Lean-verified theorem
`W20ScalarT240.caps_phase_charge_table` in
`P196.W20ScalarT240.PhaseCharge` proves, from the complete original
`capsB 23 rows = true`, for every `t < 240`:

```lean
Agent2Exterior.alternatingSum (rows.getD t []) % 11 =
  (W20ScalarT240.oddWidthCharges.getD t 0 : Int)
```

Source commit: `1102350db5ca16b0b680ef6a19a97270f796dd0c`.
PhaseCharge source SHA256:
`58187e5650b4687f3abf5f226a1aba948fdd899719309b05c002a8bd951b187d`.
The theorem is registered in `lean/registry.d/W20Charge.json`; no new
arithmetic theorem or generic normalization proof is introduced here.

The existing definition is literally
`alternatingSum (a :: as) = (a : Int) - alternatingSum as`.
Consequently the full23-cell orientation is
`x0-x1+x2-...-x21+x22`. Every one of the full240 literal
`oddWidthCharges` entries is consumed. No row equality or smaller cap-word
period is imposed. The original240 physical edges, including239-to0,
remain in the unchanged base query.

## Exact retained input

Immutable archive:
`78cd3c9cd9c5133d743ef1934547c9212242af65`,
`research/checkpoints/4363-w20-t240/receipts/cdcl-input52425.zip`,
SHA256 `f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777`.

The original model, mapping 和 CNF are pinned by their complete hashes
in `prepared/preparation.json`. The constructor's original34 completed
prefix blockers 和 all16,800 physical plus240 verified-pair constraints
remain byte-identical. The model's original `X[t][j]` semantic IDs select
the already published SAT bit vectors. No original variable is reallocated.

## Arithmetic reuse

`mod11_supplement.py` is a thin caller of the exact pinned
`StreamBits`/`Bits` implementation 和 the existing
`charge456_mod11_projection`, `charge456_mod11_plus`, 和
`charge456_mod11_minus` formulas from commit
`047f3be3f05ba1b7ac1a3da9c4b441bdad446b2b`.
All three reused Python files are byte-identical to that publication.

Projection subtracts11 once from a coefficient bounded by18. Each
subsequent input to plus/minus is a residue in0..10. The minus formula
retains the original complement-和-add12 expression; no replacement
arithmetic algorithm is used.

The separate `prepared/phasecharge-extra.cnf` allocates240,189 auxiliary
variables in306607..546795 和 contains956,952 clauses, including its
constant1 unit. Original maximum306606 和 all original1,181,020 clauses
are preserved. Appending this supplement later would give2,137,972 clauses;
no combined query was written or started.

Supplement SHA256:
`8819a72d40c7f6243e1a9ae898d3a6790e9009484c124aedea915dc1e7f1c14c`.
The actual emitted bytes, sources, receipts 和 full240 table are saved
together in `phasecharge-preparation.zip`.

## Controls 和 limitations

`control_mod11.py` checks10,216 fixed-input cases by unit consequences
only, using independent ordinary integer arithmetic as its oracle.
All passed:1,112 consistent cases and9,104 contradictions. Controls cover
every allowed input/output tuple for the projection/plus/minus operations,
the comparator/subtractor, short bit vectors, constants, identical 和
complemented input aliases, three-cell orientation, 和 full23-cell
constant examples at all240 table indices. The recorded control source
和 adapter hashes are in `controls.json`.

`audit_stream.py` separately reads the actual emitted clauses 和 checks
the exact header/count, contiguous fresh-variable interval, all240 semantic
row bindings, 和 that every reference below306607 is an original X bit
or literal1. Its actual stream audit passed:956,952 clauses,0 empty clauses, exactly240,189 fresh variables, 和24,227 referenced original X-bit/constant IDs. It does not invoke propagation or a solver.

These are software controls. The existing Lean theorem proves necessity
for actual caps; it does not formally prove this Python encoder correct.
Neither the supplement nor the stopped native query is a checked
refutation. The old native process exited137 with UNKNOWN; recovery belongs
to constructive 和 is separate from this preparation. No candidate,
returning cap, Lychrel seed or P196 decision is supplied.

Coordination: issue481/8025506522. Root owns independent source review.
