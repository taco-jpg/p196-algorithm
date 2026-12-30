# REPORT214: saturated forced-overflow cycle classification

**LEAN-VERIFIED.** Source: `reports/periodic/bulk/spatial-periods-one-through-four-paper.md`, Section 5 and Section 6.4. The package is `lean/P196/BulkCarryArithmetic/ForcedOverflow/`, with 22 modules and 37 registered endpoints.

## Exact domain and public statement

The domain is the existing integer-indexed cyclic schoolbook bulk relation, `PaperMixedCarries.CyclicStep`. A coefficient row is a function from integers to natural numbers. The period is three or four; smaller spatial periods, including constant rows, are included in the labelled-state census and then separated by exact spatial-period theorems.

`Saturated q` requires, at every integer position,

\[
1\le q_i\le17,\qquad q_i\ne9.
\]

`ActualRecurrent p q` is defined using a witnessed sequence of actual `CyclicStep p true` transitions, saturation at every phase, and a positive return of the coefficient row to its initial value. It does not assume a modular recurrence, a matrix formula, a finite table, or a residue-class conclusion.

The main endpoints are exact equivalences:

\[
\begin{aligned}
\operatorname{ActualRecurrent}(3,q)
&\iff \exists x\in\operatorname{Class3},\ q=\operatorname{coefficientRow3}(x),\\
\operatorname{ActualRecurrent}(4,q)
&\iff \exists x\in\operatorname{Class4},\ q=\operatorname{coefficientRow4}(x).
\end{aligned}
\]

`coefficient3_injective` is global, and `coefficient4_injective` is proved on the alternating-zero subspace containing every recurrent state. The equivalences therefore identify distinct classified residue codes with distinct actual recurrent coefficient rows.

## Actual carry and lift bridges

`Basic.saturated_output` derives the ordinary adjacent-residue sum

\[
q'_i=(q_i\bmod9)+(q_{i-1}\bmod9)
\]

from the actual low and high carry equations. The carry resets are proved from the coefficient bounds and exclusion of nine. Conversely, `saturated_cyclic_step` constructs both carry rows and proves an actual schoolbook step whenever the saturated row is spatially periodic.

`Semantics` proves that literal periodic coefficient rows are the ordinary adjacent sums of literal residue rows. It proves both directions of projection and evolution, using reduction of arbitrary integer indices to their genuine cyclic positions. `Lifting` constructs actual cyclic carry paths for all natural times and proves that every phase stays saturated.

For necessity, `actual_cycle3_lift` and `actual_cycle4_lift` take an actual all-time saturated carry path and an actual positive coefficient return. They extract a predecessor residue phase, prove it belongs to the exact class, and prove uniqueness of its coefficient lift. The period-four alternating-zero hypothesis is derived from recurrence, rather than added to the public input.

The temporal return theorem is unbounded:

\[
F_1^t(q)=q\quad\Longleftrightarrow\quad p_{\min}\mid t
\]

for every natural time. The possible minimum periods are two and six for period-three rows, and two, six, and twenty-four for period-four rows. `actual_orbit_eq` identifies every actual saturated carry path with this forced evolution.

## Period-three classification and census

All residues are represented by their least nonnegative representatives modulo nine. Write

\[
R=x_0+x_1+x_2\pmod9.
\]

`Class3` is exactly the union of the following classes:

| Class | Exact labelled states |
|---|---:|
| \(R=0\), all coordinates nonzero modulo nine | 56 |
| \(R=3\), all coordinates units modulo nine | 18 |
| \(R=6\), all coordinates units modulo nine | 18 |
| Total | 92 |

The map has eighteenth power equal to the identity on every residue code. The full certificate proves that the displayed classes are exactly the states avoiding zero over this full map order. `avoid3_iff` then extends the equivalence to all natural times.

| Minimum temporal period | All states | All temporal cycles | Genuine spatial-three states | Genuine spatial-three cycles |
|---|---:|---:|---:|---:|
| 2 | 8 | 4 | 6 | 3 |
| 6 | 84 | 14 | 78 | 13 |

The eight excluded constant states form one temporal two-cycle and one temporal six-cycle. The actual coefficient rows have genuine spatial period three exactly when they are not constant.

## Period-four classification and census

Every recurrent residue row has alternating sum zero modulo nine. On that subspace define

\[
M=7(x_0+x_1+x_2+x_3)\pmod9,\quad
U=x_0-x_2\pmod9,\quad V=x_1-x_3\pmod9,
\]

and \(P=UV(U-V)(U+V)\pmod9\). The factor seven is the inverse of four modulo nine. A difference pair is primitive when at least one coordinate is not divisible by three.

`Class4` requires the alternating-zero condition and one of the following exact cases:

| Class | Exact labelled states |
|---|---:|
| \(M\) a unit and \(U,V\) divisible by three | 54 |
| \(M=0\), primitive difference pair, \(P\ne0\) | 48 |
| \(M\in\{3,6\}\), primitive difference pair, \(P=0\) | 48 |
| \(M\in\{3,6\}\), \(U=V=0\) | 2 |
| Total | 152 |

The image of one residue step always has alternating sum zero. On that image, the twenty-fourth power is the identity. `recurrent_avoid4_iff` proves that the displayed union is exactly the set of recurrent states avoiding zero for all time.

| Minimum temporal period | States | Temporal cycles | Genuine spatial-four states | Genuine spatial-four cycles |
|---|---:|---:|---:|---:|
| 2 | 2 | 1 | 0 | 0 |
| 6 | 6 | 1 | 0 | 0 |
| 24 | 144 | 6 | 144 | 6 |

The eight constant states account for the temporal two- and six-cycles. Every other actual recurrent row has exact spatial period four.

## Why the certificates prove the complete classification

The period-three state space is `Fin 729`; the period-four state space is `Fin 6561`. Their digits are complete base-nine encodings, and decoding is proved. The period-four certificate is split into nine files of 729 states. The `join4`/`split4` inverse identities prove that this is a bijective decomposition of the entire state space.

All certificate conclusions are reduced by the Lean kernel with `decide +kernel`. They include full map orders, avoidance equivalences, minimum temporal periods, spatial classification, and exact census data. The finite time bounds are complete proved map orders, not experimental horizons. Theorems using reduction modulo the full order extend avoidance and return claims to arbitrary time.

Temporal cycles are counted by least-coded representatives. `canon3_exists`, `canon4_exists`, `canon3_unique`, and `canon4_unique` prove that each orbit has exactly one such representative. The census counts these representatives directly; no unchecked division of state totals is used to infer the number of cycles.

`Spatial` proves that cyclic rotation of a residue code becomes literal translation of the entire integer-indexed coefficient row. Injectivity of the lift then preserves exact spatial periods. It also proves the literal constant-row equivalences. Thus the spatial census is connected to actual rows, including every integer index.

## Transient qualification

The paper's sentence about one transient coefficient step is used with the necessary recurrent-residue qualification. `one_step_lift4` proves that a genuine saturated step whose starting residue is in `Class4` reaches its unique recurrent coefficient lift after one step.

For an arbitrary period-four initial coefficient row whose actual future remains saturated, the initial residue can lie outside the recurrent alternating-zero image. `actual4_residue_after_one` proves that its residue enters the classified set after one step, and `actual4_after_two` proves that the coefficient row enters a recurrent lift after at most two steps. For period three, `actual3_after_one` gives the one-step coefficient conclusion directly, since the residue map is invertible on its whole state space.

This qualification does not change the recurrent classes, state counts, temporal periods, or spatial periods.

## Section 6.4: actual non-overflow constraint

Here the inputs may contain zero and eighteen, but never nine. For a genuine period-three non-overflow step, put

\[
s_i=\lfloor q_i/10\rfloor,\qquad k=s_0+s_1+s_2.
\]

`cyclic3_nooverflow_formula`, `cyclic3_difference_mod21`, and `cyclic3_sum_balance` prove

\[
q'_i=2q_i-21s_i+k,
\quad q'_i-q'_j\equiv2(q_i-q_j)\pmod{21},
\quad \sum_i q'_i=2\sum_iq_i-18k.
\]

`six_nooverflow_difference` assumes six successive actual `CyclicStep 3 false` transitions whose inputs exclude nine, and proves that every pairwise difference returns modulo twenty-one. The proof uses the actual one-step carry formula at each phase and \(2^6\equiv1\pmod{21}\). It concludes a necessary congruence, not equality of rows or a sufficient cycle condition.

## Scope and verification

These are exact theorems about cyclic bulk coefficient rows. They do not produce an indefinitely overflowing finite decimal integer, classify arbitrary mixed schedules, provide finite boundary or centre templates, or prove a decimal Lychrel number exists. The general growing-family question in REPORT214 Section 7 remains outside this package.

All 22 modules compile with the repository's pinned Lean 4.19.0 toolchain. Public axiom prints use only `propext`, `Classical.choice`, and `Quot.sound`. The package has no admitted proof, custom axiom, native decision procedure, or executable evaluator in its proof source. The official repository gate independently replays the registered modules and audits the registered endpoints before publication.
