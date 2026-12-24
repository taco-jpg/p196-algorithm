# Ordinary centre-return source checkpoint

Status: SOURCE-ONLY DRAFT. No Lean process, native build, official replay, or
remote mutation has been performed for this module. Compilation and its exact
axiom/type audit are pending the parent-controlled finite gate.

Claim: `p196-k1-all-positive-ordinary-centre-return-formalization`, fence 1,
owned by Serotine 68. This source is outside the accepted build tree.

## Exact mathematical contract

For every natural starting phase `t` and every positive advance `d`, the original
counter predicate

`L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0`

is equivalent to `d % L = 0`, with periods 80, 80, 192, and 72 for the original
stored `rec0`, `rec1`, `rec2`, and `p12m9` lattices. Four additional endpoints
state the exact same classification using equality at every original row
coordinate and the arithmetic displacement

`(n + L.G t d + 1) / 2 - (n + 1) / 2`

for every starting natural length `n`. Every concrete endpoint retains the
even-overflow conjunct. There is no physical-centre realization assertion.

The registry contains ten endpoints: eight concrete classifiers and two generic
semantics interfaces. The independent audit has ten explicit imported examples
and ten fully qualified `#print axioms` commands.

## Reused verified dependencies

The source imports only `P196.K1Finite.CentreDisplacement`. Its P196 import
closure is the six previously accepted K1 modules: `K1Twist`,
`ParityFlipReduction`, `ParityFlipScan`, `ParityFlipClassification`,
`ParityFlipRows`, and `CentreDisplacement`. All dependency bytes are taken from
the actual accepted run 51671308734 artifact restored under
`evidence/ci51671308734/original/selected/files/lean/` and remain unchanged.

The proof selects `.2.2.2.1` from each of the 36 original phase-table theorems.
It does not evaluate or restate a new finite alignment table. The generic
`reduce_positive_remainder`, `half_shift_mod`, `G_mod`, and `ordMis_congr`
theorems lift the table result to arbitrary advances and starting phases.
The original shape proofs, `row_length_of_shape`, and
`double_drop_getD_eq_mod` give exact full-row semantics. The already accepted
`centre_displacement_eq` and `even_centre_shift` connect that equality to the
explicit arithmetic displacement.

The small `decide +kernel` goals supply only period-data premises already used
by the accepted parity-flip classification: positivity, the period multiplier,
one-period growth, and its divisibility. No original lattice census is rerun.

## Research and novelty

The original research is `reports/Agent14ComplementTwist.md` and
`calculation/decimal_frontier/lattice_kinks/code/agent14_complement_twist.py`.
The accepted original `K1Twist.lean` contains finite `ordRet` singleton tables
and records the all-positive ordinary classification as unformalized. The new
module consumes those tables. The previously accepted independent complement
glides concern a different coefficient-complement predicate and are not
reproved here.

## Unresolved verification obligations

All proposed proof bodies are present. There are no explicit `sorry`, `admit`,
axiom declarations, or unresolved source holes. No mathematical premise is
currently missing from the stated periodic-row problem. Since native checking
has not run, this is not a claim that elaboration or kernel verification has
passed. Independent source review found no mathematical gap or concrete API
blocker in the frozen draft. The parent's strict build, same-object canonical
replay, imported exact-type audit, and axiom inspection remain pending.

Any actual compiler error must be recorded with its original diagnostic and
repaired without changing the ten audited types. The completed review checked
the ordinary-scan membership induction, singleton tuple simplification, the
`half_shift_mod` specialization at parity 1, list-prefix coverage, all ten
explicit endpoint contracts, and strict-linter risks. No native process was
run by the reviewer.

## Complete finite gate

`run_ordinary_gate.py` is a complete controller adapted from the accepted
glides controller. Its parent-controlled activation uses the exact accepted
base `952375de0b3cda0161d4e798df36956a0e921729` and the actual cache
`serotine68-glides-952375de0b3cda0161d4e798df36956a0e921729-51671308734-1`.
The raw baseline receipts are published under the immutable checkpoint's
`glides/accepted/run.json` and `glides/accepted/canonical.json` paths.

The three manifests have distinct purposes. `source_manifest.json` records
the seven-module proof import closure. `baseline_source_manifest.json` is the
unchanged 52-module manifest from the accepted glides run.
`gate_source_manifest.json` binds their 53-source union and records the actual
seven-module import closure separately. All 52 accepted sources, replay keys,
and seven product facets remain protected even though only six of them occur
in the new proof's import closure.

Before new native work, the controller checks pinned sources, raw acceptance
receipts, all protected facets, actual object/trace keys, official checker
source/binary identity, canonical verifier/support hashes, unchanged Lake and
toolchain inputs, exact changed-file scope, and the explicit audit source pins.
Missing accepted products cause a failure requiring exact product recovery.
There is no old-source rebuild, dependency reconstruction, or old-proof replay
fallback. A no-build freshness check covers all 52 protected modules.

The only ordinary Lake build target is `P196.K1Finite.OrdinaryCentreReturns`.
The controller then strictly elaborates that source without replacing build
products, runs the unchanged canonical verifier with `--changed` at the exact
accepted base, and imports the ten explicit type contracts. Canonical scope
must be exactly one module, one project, and ten endpoint entries. Native
stages retain the accepted one-CPU, one-Lean-thread, 8 GiB address-space,
64 MiB stack, and 1200-second wall/CPU controls.

Every outcome preserves actual diagnostics, partial products, and receipts.
On a later retry, an ordinary acceptance is reused only if its source, all
seven facets, actual key, strict-build logs, canonical receipt, and protected52
provenance still match. A current accepted key without its receipt causes a
failure for evidence recovery; it is never silently deleted and replayed.
The accepted prior run's legitimate `02a_retained_new_freshness` skip is
validated separately from its nine successful native stages.

The complete workflow, registry, source, audits, manifest files, and input-pin
map are packaged for the parent. No activation or native verification of this
ordinary module has occurred during source preparation.
