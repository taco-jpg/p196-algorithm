# Exact X07 guarded arithmetic in Lean

**LEAN-VERIFIED.** The package connects the X07 scalar recurrence to ordinary canonical decimal reversal for arbitrary parameters. It formalizes mathematics already established in [AgentX07RepunitQuotient](dynamics/repunit-quotients/scalar-repunit-quotient-renewal.md) and the first-exit analysis in [AgentY13FirstExitRepunitRigidity](dynamics/repunit-quotients/repunit-quotient-three-step-return.md). These statements were previously paper proofs; this report makes no new discovery claim for their mathematical content.

The remaining conjecture is **UNDECIDED**. This package supplies the exact integer semantics needed by a future return certificate. It supplies neither an indefinitely repeatable return nor a decimal Lychrel witness.

## 1. Ordinary integer identity

Write `S(n)=n+reverse10(n)`, where `reverse10` is the repository's executable ordinary natural-number reversal. Let `R_m` reverse exactly `m` padded decimal places. For

\[
0<m\le h,\qquad 10^{m-1}<q<10^m,
\]

the theorems `reverse_repunit_mul` and `step_repunit_mul` prove

\[
\operatorname{reverse}_{10}((10^h-1)q)
=(10^h-1)\bigl(1+R_m(10^m-q)\bigr),
\]

\[
S((10^h-1)q)=(10^h-1)\bigl(q+1+R_m(10^m-q)\bigr).
\]

These identities require no residue hypothesis. Their strict lower bound excludes powers of ten, where the displayed source representation would otherwise contain a leading zero.

The proof constructs the complete least-significant-first digit word

\[
\operatorname{digits}_m(A)\;9^{h-m}\;
\bigl(9-\operatorname{digits}_m(A)\bigr),\qquad A=10^m-q.
\]

It proves the digit bounds, the nonzero leading digit, the exact value, and the reflected value before applying `DecimalDigits.reverse10_value`. Only the inner complement is padded. Trailing zeroes of the source are permitted; the theorem still uses ordinary reversal of the complete integer.

## 2. Guard and exact orbit correspondence

`Guarded h q` means exactly

\[
0<q<10^h,\qquad q\bmod9=2.
\]

The guard determines the actual decimal width `m=decimalLength q`. Charge two excludes powers of ten, so the strict interval needed above follows from the guard.

The package defines

\[
F(q)=q+1+R_{\operatorname{digits}(q)}
\bigl(10^{\operatorname{digits}(q)}-q\bigr),
\qquad Q_0=q,\quad Q_{t+1}=F(Q_t).
\]

For every guarded input, `guarded_nonpal` proves source nonpalindromicity, `guarded_step` proves the literal integer step, and `quotientStep_mod9` proves preservation of charge two. `guarded_successor` retains the guard when the new quotient is below `10^h`.

The indexing of the two orbit theorems is deliberate:

| Endpoint | Required guard | Conclusion |
|---|---|---|
| `guarded_orbit_eq` | Every `j<t` | `orbit ((10^h-1)*q) t = (10^h-1)*Q_t` |
| `guarded_orbit_nonpal` | Every `j≤t` | The actual integer at time `t` is nonpalindromic |

Thus the arithmetic identity may reach the first unguarded state, while its safety must be established separately. Strict growth of `F` also proves `fixed_exponent_guard_fails`. This is guard failure, not a claim that a palindrome must eventually occur.

## 3. Complete next-step palindrome criterion

Under the same strict canonical digit interval as Section 1,

\[
\operatorname{Palindrome}\bigl(S((10^h-1)q)\bigr)
\iff m=h\ \land\ R_m(10^m-q)=10^m-q.
\]

This includes the next addition even when it exits the guard. For `m<h`, the middle run contains a mirrored pair of nines, with raw column sum 18, excluding both palindrome-producing alternatives in the existing complete predecessor classification.

For `m=h`, the source has complementary halves. Within one half, paired raw column sums add to 18. The overflow-palindrome alternative would require each of those sums to lie in `{0,11}`, which cannot add to 18. The no-overflow alternative forces all sums to equal nine, exactly the symmetry of the padded complement. `complement_halves_step_palindrome_iff` proves this directly for arbitrary canonical complementary halves.

At a full-width exit, put `A=10^h-q`. Reflection preserves residue modulo nine, so

\[
10^h\le q+1+R_h(A)\iff A\le R_h(A).
\]

Consequently, `nonpal_exit_iff` proves that an exit is safe exactly when `A<R_h(A)`. `palindrome_exit_value` identifies the equality case as the all-nines integer `10^(2h)-1`.

## 4. Files, verification, and integration

The six modules are `Padding`, `Digits`, `Basic`, `Guard`, `Complement`, and `Exit`, all under `lean/P196/X07GuardBridge/`. The registry fragment lists 15 public endpoints. The source contains no `sorry`, `admit`, `native_decide`, custom axioms, or kernel-bypassing metaprogramming.

From the repository root, run `python3 tools/verify.py --changed` for this change. It checks the repository rules, builds the changed modules, independently replays their declarations through `lean4checker`, and audits the registered endpoints. The pinned toolchain is Lean 4.19.0; Mathlib is unnecessary. An independent semantic audit checked canonical versus padded reversal, the strict digit interval, the different guard ranges in the two orbit theorems, and the exact exit criterion.

The total scalar function assigns `F(0)=1`. Every guarded quotient is positive. The separately developed modulo-11 scalar module fixes zero, so interoperability with that convention must restrict equality to positive quotients.

Novelty audit baseline: `9959500fc224934d808725feff52f5175b6bdf1d`. The existing three-, four-, five-, and eleven-addition families, their active formalizations, and the prior ancestry searches were excluded from this scope. Future work still needs an exact physical return whose output restores an admissible input indefinitely.
