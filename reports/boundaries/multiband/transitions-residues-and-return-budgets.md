# Exact multiband transitions, residues and ordinary return budgets

## Source and completed scope

This package completes the mathematical statements in `reports/boundaries/multiband/global-residues-and-affine-run-growth-paper.md`, sections2–4. It imports the separately verified `PaperSuffixBudgets` exact optimizer and the repository's genuine ordinary outer-column potential/saturation theorems. Its new contribution is the full arbitrary-band transition and the missing derivation of all arithmetic premises from a literal legal return. It also supplies the arbitrary-band generalization of the two-band formulas underlying REPORT_205 A, without claiming the separate interface-search and affine sections.

The registry contains sixteen modules and45 endpoints. Endpoint counts are bookkeeping, not counts of independent major theorems.

## Literal templates and the actual clock

A `Layer` contains a finite block `B`, a non9 symbol `s`, and a natural `extra`. Its actual constant-run length is `extra+2`. Recursively wrapping the inner word yields exactly

`B0 s1^n1 B1 s2^n2 ... B_(r-1) sr^nr C sr^nr B_(r-1)^R ... s1^n1 B0^R`.

There is at least one band. The number of bands and all run lengths are unbounded. Every finite block and the center may contain9. Source coefficients are bounded by18; noncritical labels0 and18 are allowed by the general formulas. Canonical ordinary realizability is imposed through an actual `pairWord n` equality when needed, so unrealizable centers or leading zeros are never silently treated as ordinary integers.

The package reuses `Agent109.norm`, `normalize`, `pair` and their proved compatibility with the original `Lychrel196.step`. `norm_wrap` proves the complete digit word for either entering carry. The first digit in each band, every stable tail, the center scan, both reflected finite blocks and the final carry are retained. `actual_overflow` derives the clock from the outer block's actual reverse scan; it is not a free input to a legal transition.

The raw exterior, interior and center definitions are the literal formulas(6)–(8). `pair_padded` and `core_layer` prove the alignment recursively, including the extra leading1 in an overflow step. `rawCore_identity`, `stepWord_source` and `ordinary_source_step` give the complete successor word for any band count.

## Legal trims and exact length updates

`CoreTrim` records the literal equalities

`Araw = phase(a)^alpha ++ A' ++ phase(b)^beta`

and

`Craw = phase(s)^kappa ++ C' ++ phase(s)^kappa`.

The exterior removes its literal terminal copies of the new band symbol. Maximal trimming is unnecessary. Each target run length is the exact redistributed length from equation(10); the inductive certificate checks every inner boundary, not only the exterior and center. `CoreTrim.identity` and `legal_raw_identity` prove that redistribution preserves the entire raw word. `ordinary_legal_step` then identifies its original numeric successor.

The three finite-block length equations(11) are separate endpoints. `Path.numeric` proves the actual ordinary orbit at every time of any finite legal path. `Path.width` counts the actual0/1 overflows. No future numeric equality, abstract recurrence, or carry schedule is supplied as a hypothesis.

## Integer charges and global residues

For an interior block, `interfaceCharge` is exactly

\[
Q=2\Sigma A-(a+b)|A|.
\]

The exact raw and trim identities are equations(12)–(13), including the sums of actual outgoing carries. The exterior charge `exteriorCharge` is

\[
R=\Sigma B-s|B|,
\]

and `exterior_charge_raw` proves the full integer identity(16), not only its residue. A corresponding exact center identity is also proved.

The global `span` is the length of the entire centered subword beginning with an interface, minus one copy of that interface block. Thus it is precisely `|B_j|+M_j`, with every inner band, finite block and center included. Its change

\[
H'=H-\alpha+\beta
\]

is derived from the literal trim and whole-inner-word length identities. It is not assumed independently of the word transition.

The proofs first establish weighted identities without any invertibility hypothesis:

\[
Z=Q-(a-b)H,\qquad E=2R+s|q|,
\]

\[
Z'=2Z+18X,\qquad E'=2E+18Y,
\]

where `X` and `Y` are explicit integer combinations of the actual carries, symbols and lengths. This proves doubling modulo9 for every interface simultaneously, including nonunit differences.

`inverse9` is the literal inverse table modulo9. Kernel-checked finite arithmetic establishes its use for bounded source labels and signed adjacent differences. `interior_invariant_step` and `outer_invariant_step` prove the paper's exact normalized expressions

\[
I=(a-b)^{-1}Q-H\pmod9,\qquad
J=2s^{-1}R+|q|\pmod9.
\]

`phase_preserves_unit`, `Config.step_unit_charges` and `Path.unit_charges` prove that the required unit condition persists throughout every legal path. The finite inverse check does not replace any carry, span or alignment argument.

## Signed closed returns and suffix constraints

`ReturnLayers` requires equality of every finite block and label, and records the actual signed change in each natural run length. `ClosedReturn` also requires the center to return. Negative and zero gains are retained until strict growth is explicitly requested.

`Path.overflow_gain` proves equation(18): the number of actual overflows is twice the sum of the signed gains. For a return time divisible by6, six repeated weighted doublings restore every residue. Closing the block charges and labels then yields

\[
s_1R_1\equiv0\pmod9,\qquad
(s_{j-1}-s_j)R_j\equiv0\pmod9,
\]

where each `R_j` is the full signed suffix sum. `Path.suffix_residues` derives exactly this system from the legal path; the system is not part of its input.

The six-divisibility premise is retained for arbitrary nonunit labels, as required by the source's explicit warning about the6/12 cycle. For a returning unit outer label, `Path.unit_six_period` derives it from the existing complete decimal bulk-return theorem. No separate six-period assumption is made in the unit corollaries. `Path.unit_signed_gains` then proves divisibility by9 of every signed coordinate, including nongrowing returns.

For strict growth, the signed-to-natural conversion preserves every coordinate and sum. The imported exact optimizer therefore applies without loss. `Path.arithmetic_minimum` and `Path.every_suffix_bound` give the exact necessary lower bound for the total and every suffix. The optimizer's attaining vector and source numerical table remain in [`PaperSuffixBudgets`](../../bands/constant-runs/exact-suffix-gain-budgets.md); arithmetic attainability is not identified with realization by a finite decimal template.

## Genuine ordinary period bounds

`pairWord_admissible` derives the original finite-word conditions from an actual canonical pair word, including its positive outer coefficient, complete symmetry, bounds and central parity. `Path.folded` connects every word and width in the path to the existing indexed `iterPairs` normalization, retaining every in-range coefficient.

Returning the literal outer block and its label automatically returns the outer coefficient even when the outer finite block is empty. The existing outer-potential theorem therefore proves the actual closed-return overflow budget. Combined with the derived charge constraints, `Path.period_bound` proves

\[
m\ge4R_1^*.
\]

Under the unit-charge hypothesis, every strictly positive coordinate is at least9. The proved endpoints give

\[
K\ge18r,\qquad m\ge36r.
\]

For the stronger saturation result, the only extra geometric condition is the source's initial prefix bound `|B0|+n1 >=3`. Positive gain keeps those positions in the same returning block/band prefix. `closed_prefix` derives the actual three-column return rather than assuming it. The saturation theorem then excludes equality when the exact optimum is odd and divisible by3, giving `4R1*+6`. The unit specialization is

\[
m\ge36r+6\quad\text{when }r\text{ is odd}.
\]

Both ordinary bounds start with an integer `n`, its literal initial pair-word equality, the finite legal transition certificates, a closed finite-block/label return and the stated gain hypotheses. They require no supplied charge congruence, width increase, returned prefix or assumed final ordinary orbit identity.

## Validation and boundaries

All modules compile with Lean4.19.0 and the repository's existing standard-library imports. Registered endpoints use only permitted kernel axioms. The core transition/charge/ordinary bridges received an independent read-only semantic review; the final integration gate also rebuilds the selected modules, independently replays them with lean4checker, and audits every registered endpoint.

These are exact transition, invariant and necessary-condition theorems. They do not establish the existence of a closed interface cycle, realization of an arithmetic-optimal gain vector, indefinite repetition of a concrete finite template, palindrome avoidance or a decimal Lychrel number. Section5 finite-state checker details and section6 affine matrix theorems are separate workstreams.
