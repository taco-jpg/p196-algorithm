# Complete all-modulus phase and carry covariance classifications

**LEAN-VERIFIED.** This package converts the full mathematical classifications in three source reports:

- `reports/digit-carry/covariance/phase-beta-no-go.md`;
- `reports/digit-carry/covariance/time-vary-carry-no-go.md`;
- `reports/digit-carry/covariance/vector-carry-covariance.md`.

All three retain their original decimal cyclic-bulk scope: temporal period8, spatial period48, the literal rec2 rows, and covariance on every reference row and every signed single-site perturbation that stays in0..18. This package does not require the adjacent-pair perturbations used by [`PaperSpatialWeightsMod198`](actual-carry-spatial-weights-mod198.md).

## Statement and parameter spaces

For phase t and a cyclic coefficient row P, the most general ansatz treated here is

\[
C_t(P)=\sum_{j=0}^{47}10^j\bigl(\beta_tP_j+\alpha_{t,j}d_j(P)\bigr)\pmod M.
\]

The eight beta coordinates and384 alpha coordinates are independent. The sole normalization is beta0 congruent to1 modulo M. The actual ascending and descending carries satisfy the binary cyclic schoolbook recurrences, and the successor uses the actual normalized decimal digit sums. The covariance multiplier is11 at even phases and2 at odd phases.

`all_moduli` proves, for every M>=2, that such coefficients exist if and only if M divides99. Its public predicate `FiniteFeasible` uses `Fin392`, with beta at indices0..7 and alpha at indices8..391. `phase_charge` proves the displayed formula for these coordinates. `finite_feasibility_iff` shows that the convenient total-function implementation has no additional effective variables.

`time_all_moduli` fixes every beta to1 and retains exactly384 independent phase/spatial carry coefficients, represented by `Fin384`. `vector_all_moduli` also makes the carry vector independent of phase, retaining exactly48 coefficients, represented by `Fin48`. Each again proves existence if and only if M divides99. All coordinates are arbitrary integer representatives; normalization is a congruence, so the interfaces impose no special choice of representatives.

## Actual test and carry bridge

`SingleTest` is the existing literal rec2 validity predicate together with slot<=96. `base_single_test`, `single_test_shape`, and `single_test_iff` prove that this is precisely the eight reference rows and all valid signed single-site inputs, with no additional coefficient or carry restriction.

The exact clock and all384 coefficient entries in the three original committed `lat2.txt` snapshots match the imported snapshot in `agent3_spatial_mod198`. The package reuses the already kernel-checked input/output carry existence and uniqueness results in `PaperSpatialWeightsMod198.Verified`; it does not reconstruct an unrelated abstract matrix. `SingleCovariance` quantifies any actual input ascending/descending carry solutions and any actual output descending solution. `actual_single_signature` applies those genuine solutions to the covariance hypothesis. `actual_single_equation` subtracts the reference equation at the same phase.

`phaseTerms_evaluate` and `phaseEquation_evaluate` prove that substituting the geometric weights into the literal768-coordinate equation preserves exact integer evaluation. Every following finite identity is checked on this expression. The source F0/F1 formulas are supplied by the imported `actualStep_bulk` theorem, which derives them from the actual decimal digit sums and binary carry equations.

## The seven phase-multiplier witnesses

The four stable-site differences at j=0 with perturbation-1 are the negatives of

\[
11(\beta_1-\beta_0),\quad2(\beta_2-\beta_1),\quad
11(\beta_3-\beta_2),\quad2(\beta_4-\beta_3).
\]

The sign agrees with the source's `witness.py`; covariance makes either sign zero. The remaining three exact differences are

\[
(10^{47}+1)\beta_1-11\cdot10^{47}\beta_0,
\]
\[
11\cdot10^5(\beta_3-\beta_2)+10^4\alpha_{3,4},
\]
\[
-79\cdot10^4\beta_4-2\cdot10^5\beta_3-2\cdot10^4\alpha_{3,4}.
\]

`seven_witness_tests` checks every input's actual admissibility. `stable_site_witnesses`, `wrap_witness`, `carry_witness_two`, and `carry_witness_three` prove these as exact identities for arbitrary integer parameters. `seven_equations` derives all seven modular equations from actual covariance on the full original single-site family.

`seven_equations_modulus_divides99` is an unbounded integer elimination lemma. It derives divisibility of1980000 and of11(10^48-1), then uses the exact Bezout identity

\[
50000000000000000000000000000000000000000000\cdot1980000
-9\cdot10999999999999999999999999999999999999999999999989=99.
\]

This equivalent elimination avoids modular cancellation side conditions. It assumes neither a bound on M nor primality or coprimality. `actual_covariance_modulus` supplies all its hypotheses from the actual source model.

## Earlier witness systems and sufficiency

`time_witnesses` specializes the original three time-dependent-carry differences to

\[
1-10^{48},\qquad10^4\alpha_{3,4},\qquad
-99\cdot10^4-2\cdot10^4\alpha_{3,4}.
\]

`vector_witnesses` also checks the additional source positions j=2 in phases0 and1 and obtains the original constant-vector differences

\[
1-10^{48},\qquad10\alpha_1,\qquad-990-30\alpha_1.
\]

`time_witness_gcd` and `vector_witness_gcd` verify the source gcd99 computations. The earlier complete classifications follow by literal parameter specialization of the stronger phase-multiplier theorem; they do not require any additional tests.

For sufficiency, `standard_phase_weights` identifies beta=1 and alpha=0 with the standard10^j charge. `standard_parameters_covariance` applies the proved actual-carry telescope modulo99 and reduces it to every divisor. This argument is valid for all admissible cyclic rows, hence covers all the required tests without a finite scan.

## Source-to-endpoint map

| Source obligation | Lean endpoint or module |
| --- | --- |
| Exact original reference/single-site family | `base_single_test`, `single_test_shape`, `single_test_iff` |
| Actual carries and digit normalization | `SingleCovariance`, `actual_single_signature`, `actual_single_equation`, imported `Verified`/`Standard` |
| Eight beta plus384 alpha coordinates | `phase_charge`, `finite_feasibility_iff` |
| Seven exact phase-multiplier identities | `stable_site_witnesses`, `wrap_witness`, `carry_witness_two`, `carry_witness_three` |
| Arbitrary-modulus elimination | `seven_equations_modulus_divides99`, `actual_covariance_modulus` |
| Every divisor is attainable | `standard_parameters_covariance`, `feasible_of_divisor` |
| Phase-beta source classification | `all_moduli` |
| Time-dependent carry source classification and witnesses | `time_all_moduli`, `time_witnesses`, `time_witness_gcd` |
| Constant-vector source classification and witnesses | `vector_all_moduli`, `vector_witnesses`, `vector_witness_gcd` |

## Verification and limits

All seven modules compile with Lean4.19.0 and Std. The37 listed endpoints print only the permitted axioms `propext`, `Classical.choice`, and `Quot.sound`; closed witness-validity and gcd checks use none. The finite identities are kernel reductions. The package contains no `sorry`, custom axiom, `native_decide`, or external arithmetic oracle. The scalar elimination module also passed independent `lean4checker` replay during construction; the official repository gate supplies the complete package replay.

The source scripts' randomized controls and prime scan are not treated as proofs and are not needed for the formal classification. Spatially independent pair weights belong to the distinct [`PaperSpatialWeightsMod198`](actual-carry-spatial-weights-mod198.md) theorem. Nonlinear or nonlocal observables, finite-centre boundary terms, centre existence/nonexistence, and all-time ordinary reverse-and-add orbits remain outside these three statements. No decimal Lychrel existence claim follows.
