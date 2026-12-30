# Compact residual Context: source argument

Status: CLOSED_SOURCE_ONLY_NATIVE_PENDING.

## Literal boundary

The imported residual53 definition is the exact 18-row list at source 4805f13e13b4e3fba30ddae8610acadf37ae0e34. Every row has five coefficients, first three [12,10,7], fourth in {12,13,14,15}. The new residual53_prefix_ge10 statement records precisely the first-four equality plus 10 <= fourth <= 18. Its ordinary decide proof is a closed literal Bool equality. Static review checked the literal source only; no physical predicate, recurrence, Lean decision, or generator was run.

## Actual phase53 exclusion

The membership premise supplies the literal fact for Q = (rows.getD (b+53) []).take 5. List.all_eq_true followed by of_decide_eq_true yields:
Q.take 4 = [12,10,7,Q.getD 3 0], 10 <= Q.getD 3 0, Q.getD 3 0 <= 18.
List.take_take reduces take4(take5 actualRow) to take4 actualRow. The bounded Nat is taken from that SAME actual prefix, not an independently selected witness. The exact imported caps_prefix53_nat_ge10_excluded consumes those three facts with the SAME width, rows, capsB proof, base and base-domain proof. Its width premise is 4 <= width.

The phase53 entry is still membership of an actual take5 row in the saved five-coefficient list. The proof does not assume the fifth coefficient has any particular value, and does not claim that an actual width-four cap satisfying this take5 entry exists. The stronger underlying compact theorem handles an actual take4 prefix directly.

## Original residual24 composition

The entire binder block of caps_residual24_compact_excluded agrees, modulo whitespace, with caps_residual24_cover18. This preserves width15, phase27.take7, phase36 coefficient4=13, the actual Fin8 code, its H22+2H23+4H24 equality, code.val/2=1, and the SAME residual24 entry. The existing theorem's second conjunct supplies exactly the phase53.take5 membership consumed above. The only derived numeric premise is 4 <= width from 15 <= width.

There is no independent code choice, no inference of an old code1 hypothesis from a row match, and no fresh forest/provider premise. The conclusion is conditional on the exact original residual24 hypotheses, not a global P196 resolution.

## Dependency and elaboration boundary

Physical modules and theorem namespaces are recorded separately. The first import provides the compact obstruction namespace; the second provides the exact residual53 definition and cover18 theorem. The imported JointPhysical declaration is the existing JointChargeSupport.highCarry. All three new statements, all three directly called project declarations, and four supporting declarations have complete type/body/source intervals.

The compact two-source peer with 278 checks and the Fresh43 SOURCE02 peer with 17,101 checks are reused. Their source-only/native-pending status is preserved. The separately closed 9-source direct Through58 route is not imported or needed by this Context. No source changed; no native acceptance, executable invocation, restored object, or downstream adoption is asserted.
