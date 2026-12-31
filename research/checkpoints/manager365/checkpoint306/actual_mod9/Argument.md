# Conditional chronological mod9 bridge

Status: SOURCE_ONLY_UNCOMPILED. This packet adds two modules; every frozen family, inverse-mask, and Foundation source remains literal. The JavaScript checks compare text, identities, interfaces, and audit coverage. They do not execute Lean.

## Complete coefficient sum

Write b = 11(k+1). The selected family has extraBlocks k = b-1 and length L(k) = 24b-3. Its complete oldest coefficient word is the 24-periodic extension of

[10,18,0,2,0,11,9,8,2,5,18,5,2,8,9,11,0,2,0,18,10],

with zero coefficients at period positions 21,22,23. The complete 21-position portion sums to 148, and the complete 24-position period also sums to 148. The new source proves a generic block-sum identity by induction on the number of complete periods, then applies it to b-1 complete periods followed by the final 21-position portion. Thus no omitted tail is counted as another complete word, and

coefficientSum (oldest k) (L k) = 148 * 11 * (k+1).

The existing complete-family theorem supplies the true center: L(k)=2(132k+130)+1, with the center coefficient 18 when k is even and 0 when k is odd. The new family_block_geometry theorem retains that complete center clause alongside the sum. No even-width alternating-sum argument is substituted.

## SAME canonical number

The new generic value_mod_nine_sum theorem follows the actual DecimalDigits.value zero/successor equations and 10^i mod9=1. Consequently value(oldest k,L k) mod9 = 8(k+1) mod9.

For the supplied Canonical N d (L k), the complete columns premise is

forall i < L k, columnSum d (L k) i = oldest k i.

The accepted step_eq_word_value theorem identifies step N with the value of this exact paired word. Foundation.step_mod9 gives step N mod9 = 2N mod9. Since 2 is invertible modulo9, the new double_mod_nine_cancel theorem gives N mod9 = 4(k+1) mod9. This uses the supplied canonical d itself; there is no independent digit realization or existential replacement.

## Actual age

The new orbit_mod_nine_phase theorem is an induction on the supplied age tau using Foundation.step_mod9:

orbit n tau mod9 = n*2^tau mod9.

Specializing n=196 gives 7*2^tau mod9. The five-input public same_actual_oldest_phase therefore proves

(4*(k+1)) % 9 = (7*2^tau) % 9
and
not (3 divides k+1).

The second conclusion reduces the exact SAME canonical residue modulo3 and uses the separately proved induction that orbit196 never has residue0 modulo3. The source retains the true tau throughout. It does not set tau to the artificial width-compatible value 2L-2 or infer actual membership from width.

## SAME all-mask parent

The eight-input same_incoming_canonical_phases theorem takes the supplied Canonical N d M, its full paired word x, and CompleteIncoming k M x. One application of accepted representation_next to this d/x supplies its genuine image. CompleteIncoming supplies the exact next width L k and every next column, so the image is the same oldest-family word. Reusing the preceding residue theorem yields N mod9 = 2(k+1) mod9 and step N mod9 = 4(k+1) mod9. The full incoming record is retained first.

The nine-input same_actual_mask_parent_phase additionally takes the true positive age tau and Canonical(orbit196(tau-1)) d M. The unchanged exhaustive complete_incoming_iff supplies M=L k and the complete reflected block-choice description of this same x. The equation (tau-1)+1=tau is derived from positiveAge. The result retains all of:

- CompleteIncoming k M x;
- M=L k;
- one reflected choice function describing every column of the supplied x;
- orbit196(tau-1) mod9 = 2(k+1) mod9;
- 2(k+1) mod9 = 7*2^(tau-1) mod9;
- 4(k+1) mod9 = 7*2^tau mod9;
- not (3 divides k+1).

No parent digits are allocated independently, and no mask is selected by replacing the supplied parent.

## Exact scope

These are conditional actual-canonical bridges. This packet does not add an Original7 wrapper or establish that any original caller's oldest word equals this entire family. Such an application must obtain the canonical witness, complete columns, and true chronological age from the existing actual record. The standalone parent bridge also requires its genuine full incoming map and a positive true age.

The exclusion applies only to the divisible-by3 parameter arm of this exact complete family under the stated actual membership condition. The other parameter arms, the general q3=1 branch, and the global P196 claim remain unresolved. No new physical-word search, provider proof, native compile, official replay, runtime audit, or ref update occurred.

## Audit specification

Core: 13 queries / 28 arguments / 1 complete definition-body assertion.
All-mask attachment: 2 queries / 17 arguments.
Public aggregate: 15 queries / 45 arguments.
Imported project interfaces: 22 queries / 47 arguments / 17 complete body assertions.
Combined: 37 queries / 92 arguments / 18 complete body assertions.

Every public theorem is reapplied at its full literal type with all ordered inputs. Every selected public/imported definition has a complete body equality or iff assertion. The recursive orbit/value definitions are checked by full function equations with funext/cases/rfl specified in the audit. All axiom-query commands remain unexecuted.
