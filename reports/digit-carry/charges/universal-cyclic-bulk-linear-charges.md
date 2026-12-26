# Universal cyclic bulk linear charges

## Source and completed scope

This package converts `reports/digit-carry/covariance/bulk-linear-charges.md` and its result note. The earlier `K1Charges` bundle checked the rec2 rows and multiplier arithmetic and classified only three small base/period/modulus cases. The new proof establishes the universal classification, exact count, arbitrary-row multiplier laws, actual carry bridge, and the report's decimal consequences.

For every base `b >= 2`, cyclic spatial period `m >= 1`, and modulus `M >= 2`, let

\[
Q_q(P)=\sum_{i=0}^{m-1}q_iP_i\pmod M.
\]

The charge is independent of the ascending and descending formal carry streams in both overflow modes exactly when

\[
q_i\equiv b^iz\pmod M,\qquad
(b^2-1)z\equiv0\pmod M,\qquad
(b^m-1)z\equiv0\pmod M.
\]

There are exactly `gcd(M,b^2-1)` weight classes when `m` is even and `gcd(M,b-1)` when `m` is odd. The associated update multipliers are 2 and `b+1`.

## Formal independence is an actual universal predicate

`FormallyCarryFree b M m q` quantifies over both overflow values and every integer coefficient row and pair of integer carry arrays. It requires the weighted output with those arrays to agree modulo `M` with the weighted output when both carry arrays are zero. Thus the definition expresses independence directly; it does not assume the local cancellation equations that the proof is meant to derive.

`weighted_bulk0` and `weighted_bulk1` prove the complete weighted identities by exact cyclic reindexing. Unit impulses in the two carry arrays then force the local coefficients

\[
q_i-bq_{i-1},\qquad q_i-bq_{i+1}
\]

to vanish. Those equations imply the overflow-mode descending coefficient as well. Conversely they cancel every carry term in both modes. `formally_free_iff` proves this equivalence, and `formal_classification` proves the geometric form above.

The algebra uses arbitrary integer representatives and makes no assumption that `b` or `M` is prime or invertible. The public count specializes to canonical residue vectors with entries in `0..M-1`.

## Exact counting

The two seed conditions reduce, according to the parity of `m`, to one annihilator condition

\[
M\mid Az,\qquad A=b^2-1\text{ or }b-1.
\]

For any positive `M`, `annihilatorSeeds` lists the residues

\[
z=\frac{M}{\gcd(M,A)}k,\qquad 0\le k<\gcd(M,A).
\]

The proof establishes membership exactly when `z<M` and `M | A*z`, proves no duplicates, and proves that the list length is `gcd(M,A)`. Mapping these seeds to the canonical geometric vectors remains injective because the first coordinate is exactly `z` when `m>0`. `exact_charge_count` packages the three necessary parts of an exact cardinality assertion: duplicate-freeness, complete membership equivalence with the universal formal-carry predicate, and the stated length.

## Actual carry and itinerary bridge

The source formulas are tied to `MultiCounterJunction.TStep`, the existing schoolbook transducer. For a cyclic array of states `s_i`, the ascending carry is `s_i.a` and the source's descending carry is `s_(i+1).h`. The predecessor transition supplies the delayed upper digit used during overflow. These facts derive both actual quotient-carry recurrences and the exact signed coefficient formulas.

`cyclic_tstep_multiplier` therefore starts with literal cyclic `TStep` transitions and concludes the correct multiplier. The signed formula and the charge update are conclusions, not extra assumptions. `actual_charge_iterate` composes these actual transitions for any supplied itinerary length, with its factor defined as the product of the actual mode multipliers.

These are cyclic bulk statements. They do not discard finite-word boundary terms and then claim an ordinary finite-centre theorem. No converse realization of an arbitrary cyclic bulk as an integer orbit is needed or asserted.

## Decimal rec2 specialization

For base 10, period 48, and modulus 99, every seed residue is allowed, giving exactly 99 classes. `decimal_charge_zero_iff` proves that the ordinary `10^i`-weighted charge vanishes modulo 99 exactly when its unweighted sum vanishes modulo 9 and its alternating sum vanishes modulo 11. `decimal_weighted_zero_iff` gives the corresponding exact statement for an arbitrary classified scale `z`.

The literal rec2 data, their eight zero charges, and the previously verified multiplier arithmetic are imported from `K1Charges`; no copied table is added. A general list-to-weighted-sum identity connects its stored `charge` function to the new dot product. `rec2_all_classified_charges_zero` then proves vanishing for every carry-free linear weight, on every one of the eight rows.

For the alternating overflow clock beginning with 1, the factor after `2n` additions is `22^n`. Combining the actual itinerary theorem with the existing `22^96 = 55 (mod 99)` arithmetic proves the report's 192-step consequence: if the cyclic bulk charge returns, then `99 | 54Q` and `Q=0 (mod 11)`. This theorem assumes the actual 192 transitions and charge return; it does not infer a return or an infinite integer orbit from the multiplier.

## Module map and verification

| Modules | Content |
| --- | --- |
| `Congruence`, `Cyclic` | Integer modular arithmetic and exact cyclic weighted reindexing |
| `Classification`, `Updates` | Geometric classification, universal formal independence, and both multiplier laws |
| `Actual`, `Iteration` | Original transducer bridge, arbitrary itineraries, and the precise alternating-clock return implication |
| `Annihilator`, `Weights`, `Counting` | Explicit residue enumeration, geometric vector injectivity, and the complete gcd count |
| `Decimal` | All 99 decimal classes, CRT interpretation, and every rec2 row for every classified charge |

All ten modules compile under Lean 4.19.0. The 39 registered endpoint axiom reports use only permitted axioms. The standalone annihilator component also passed independent kernel replay before integration. No bounded search stands in for the general base, period, or modulus assertions.

The classification deliberately treats the carry streams as independent formal variables. It does not prove that physical carries vary independently, or classify the additional invariants that could exploit their correlations. Phase-dependent weight systems, finite-centre fluxes, nonlinear invariants, width exclusions, and decimal Lychrel existence remain outside this theorem.
