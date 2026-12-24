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
