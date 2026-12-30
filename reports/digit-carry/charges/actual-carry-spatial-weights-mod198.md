# Complete actual-carry spatial-weight classification on rec2

## Source and exact theorem

This package converts the complete theorem in `reports/digit-carry/covariance/spatial-weights-mod198.md`. Its source data and finite certificate generator are the committed files under `calculation/digit-carry/physical-carry-invariants/spatial-weights-mod198/`. The eight coefficient rows are imported from the already verified `K1Charges.W2`; they are not retranscribed into a new mathematical definition.

There are eight phases and48 cyclic positions. The768 independent coordinates consist of384 pair weights and384 descending-carry weights. At phase t, the charge is

`C_t(P) = sum_j (v_(t,j) * P_j + w_(t,j) * d_j(P))`.

The alternating clock is10101010, with multipliers11 and2. The domain contains the eight reference rows, every coefficient-range-valid signed one-site perturbation, and every coefficient-range-valid signed adjacent-pair perturbation, including cyclic wrap. It contains exactly2252 tests.

`all_moduli_finite768` proves that, for every natural modulus M>=2, a normalized solution of this actual-carry covariance problem exists if and only if M divides198. Its weight vector has type `Fin 768 -> Int`, and the first coordinate is normalized by congruence to1 modulo M. There is no supplied matrix solution, finite upper bound on M, or independence assumption about physical carry bits.

The equivalent integer-representative interfaces are `feasible_iff_divisor`, `residue_feasible_iff_divisor`, and `all_moduli`. The normalization bridge proves that choosing the first integer representative to be exactly1 loses no residue-class solution.

## The complete test domain and actual carries

Each phase has289 candidate slots: one reference,96 signed one-site perturbations, and192 signed adjacent-pair perturbations. `input_base`, `input_single`, and `input_pair` identify the literal coefficient functions. `tag_shape` proves the enumeration has exactly these forms, while `source_codes_bounded` proves every legal phase, site and sign combination occurs. `validTag_iff` removes exactly candidates having a coefficient outside0..18.

The accepted counts by phase are284,284,269,289,284,284,269,289, totaling2252. `exact_test_count` proves the total for the original `testTags` definition. To keep this kernel computation small, `quick_valid_iff` first proves an equivalent test that checks only the altered positions. Every unchanged position inherits the existing verified rec2 coefficient bounds. This optimization changes neither the domain nor its cardinality.

`CyclicCarry` is the literal binary schoolbook recurrence in either direction:

`a_(j+1) = [P_j + a_j >= 10]`,

`d_(j-1) = [P_j + d_j >= 10]`.

For each accepted input and its actual output, `CarryTables` supplies four compact binary masks and an output reset position. The eight phase modules check both recurrences at every cell. They also check a nonnine input anchor and a nonnine output anchor. Some output rows begin with9, so the output anchor is allowed to be elsewhere.

`PeriodicCarries.cyclicCarry_unique` proves uniqueness from an arbitrary nonnine anchor by deterministic propagation around the complete48-cell cycle. `actual_carry_semantics`, `actual_input_carries_unique`, and `actual_output_carries_unique` therefore construct and identify the actual carries on every test. Caller-supplied carry solutions are proved equal to the checked solutions internally.

The public `ActualCovariance` predicate uses those literal carry recurrences and the actual digit-sum output

`(P_j+a_j) mod10 + (P_(j-gamma)+d_(j-gamma)) mod10`.

It does not assume the signed source formulas. `actualStep_bulk` derives both F0 and F1 from the carry quotient identities and the division algorithm, with the exact predecessor offsets in the paper. `actual_covariance_iff` proves equivalence between the public actual-carry predicate and its computed values on the finite domain. Carry existence is proved for every test, so this equivalence cannot hold merely through an empty set of actual carry solutions.

## Exact integer and modulo4 certificates

`Rows` keeps all768 variables. Its sparse equation is the successor charge minus the required multiple of the input charge. For a perturbation, the reference equation at the same phase is then subtracted. `equationTerms_evaluate` proves this interpretation, and `actual_matrix_equations` derives every such equation from actual covariance. Both the perturbation and reference equations have already been established before subtraction.

The original integer witnesses have the following term counts and right-hand sides:

| Certificate | Terms | Right-hand side |
|---|---:|---:|
|0|66|57722492937563942400|
|1|75|-20438186631342374822400|
|2|389|-66109667096044368096840629247895333360281104449322505169610391005188121785752|
|3|393|1835319004200821590347687954670075948937815901849781099479800727332204713303180|

The four integer certificates and the82-term modulo4 certificate were reconstructed from the committed generator. Python generates only witness data. The Lean kernel checks every coefficient cancellation against the actual row definitions and checks that every used source tag is valid.

The larger integer certificates are split into25 blocks each, with at most16 source equations per block. Every block checks the exact integer normalization of the previous coefficient vector plus the next source combination. `certificate_block` composes these equalities. The final vector has only coordinate0, with coefficient equal to the negative of the stated right-hand side. The partition theorems prove these blocks cover the original389 and393 terms exactly. This is the original full certificate, not a subset of its equations.

`Linear` proves soundness of sparse coefficient merging, zero removal, scaling, and modular reduction for arbitrary integer assignments. The certificate consequences therefore hold for every modulus. In particular, the four actual equations force M to divide each right-hand side. `certificate_rhs_gcd` checks their exact gcd396, and `feasible_divides396` derives M|396.

The modulo4 witness cancels every coordinate except coordinate0, where the residue is2. Since that coordinate is normalized to1, any feasible modulus divisible by4 would force4|2. `feasible_not_multiple_four` proves the contradiction. Finally, `divisor396_without_four` proves the unbounded arithmetic implication from M|396 and4 not dividing M to M|198. Its only small finite arithmetic concerns divisors of4; it does not search a bounded list of candidate moduli.

## Explicit sufficiency from actual carries

The modulo2 weights are exactly the paper's three nonzero pair weights: coordinates0,1 and49 are1, and all other pair and carry weights are0. `parity_charge` identifies the charge as P0+P1 at phase0, P1 at phase1, and0 at all other phases.

`parity_actual_covariance` proves these weights on every permitted test directly from actual carries. At phase0, the first two coefficients remain between3 and5, fixing the two carries used by the relevant output digit to0. At phase7, the relevant neighboring coefficients remain at least10, fixing the needed carries to1 and making both output charge contributions even. The other phases either have zero charge or an explicit factor2. The proof is uniform over every signed perturbation in the domain and over every actual carry solution.

Modulo99, `standardWeights` has pair weights10^j at every phase and zero carry weights. `standard_actual_covariance` derives the charge multiplier from the already proved full cyclic carry telescope in `PaperBulkLinearCharges`, after connecting the literal digit-sum output to its signed formula. Both overflow modes are covered.

The explicit simultaneous weight is

`weights198 i = (100 * standardWeights i + 99 * parityWeights i) mod198`.

It reduces to the standard weights modulo99 and the three-support weights modulo2. Its first coordinate is exactly1. `weights198_actual_covariance` combines the two genuine covariance laws, and `feasible_of_divisor` reduces the same weights to every divisor of198.

`charge_agreement_768` proves that no coordinate outside0..767 affects any source or target charge. `finite_feasibility_iff` then gives the exact finite768-coordinate formulation used by the final source theorem.

## Modules and verification

| Modules | Responsibility |
|---|---|
|`PeriodicCarries`, `Definitions`, `Domain`|Literal carry relations and complete source test grammar|
|`CarryTables`, `Phase0` through `Phase7`, `Verified`|Every actual carry witness and the actual-to-matrix bridge|
|`QuickValidity`, `TestCount`|Equivalent bounded-site validity check and exact2252 count|
|`Linear`, `Rows`, `BlockCertificates`|Sound sparse linear arithmetic and source equation interpretation|
|`CertificateData`, `Certificate0` through `Certificate3`, `Torsion`|All five original finite proof witnesses|
|`Arithmetic`, `Necessity`|Unbounded gcd396/modulo4 necessity argument|
|`Parity`, `Standard`, `Sufficiency`|Actual mod2/mod99 solutions and explicit CRT weights|
|`FiniteWeights`, `Semantics`, `Main`|Exact768-variable public predicate and full iff theorem|

The root is `P196.Periodic.Bulk.SpatialWeightsMod198.Main`. All32 modules compile in Lean4.19.0 using the standard library and existing repository proofs. The50 registered endpoints include the exact source-domain, actual-carry, certificate, sufficiency, and classification statements. Printed theorem axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`. The heavy certificate and phase checks were built with an8GB virtual-memory limit and a20-minute per-module timeout. Independent semantic review checks the source mapping; the repository's official gate and lean4checker replay are required before publication.

The theorem concerns this precise cyclic-bulk ansatz and finite local test domain. It does not classify arbitrary nonlinear or nonlocal invariants, derive finite-centre interface terms, exclude centre widths, supply an all-time decimal orbit, or prove decimal Lychrel existence. The source's random numerical controls are not needed by the proof and are not presented as new formal claims.
