# Independent statement review: P5AfterFiveExclusion

**Verdict: PASS_STATEMENT_REVIEW. No specification error found.**

Reviewer: /root/eroding_run, researcher530's separate R-to-S author. This is an independent read-only review of the root-authored final composition. No Lean compiler, checker, dependency builder, inverse enumerator, rank propagator, or alternative proof was executed for this review.

## Exact reviewed source

- File: P5AfterFiveExclusion.lean
- Git blob: a221eb78bda0b65885fac5965ab95e7766660172
- SHA256: c6249b1e683a85a08776c8467d5f8de8bb93f3f81adbe1c322ee6be90a3dfb0c
- Bytes:3568
- Namespace: P196.Direct196Nongrowth.P5AfterFiveExclusion

The complete source and the actual imported contracts for terminal S3125, R-to-S, Q-to-R, incoming P5415 growth, growing P-to-Q, and QTarget were read. The existing compile02 receipt reports exit0 on this exact source. Its four axiom reports contain only propext, Classical.choice and Quot.sound. This review does not substitute for root's required official replay or imported endpoint audit.

## Endpoint contracts

| Endpoint | Required age | Exact exclusion |
| --- | --- | --- |
| numeric_after_three_no_seven_four_twelve | t>=3 | Prefix (columnSum r L) L 7 4 12 |
| numeric_after_four_no_q_target | t>=4, L>=5 | The exact QTarget of the supplied current q |
| numeric_after_five_no_p5 | t>=5, L>=5, z=13 or14 | Supplied P prefix [5,4,15,9,z] |
| decimal196_after_five_no_p5 | t>=5, L>=5, z=13 or14 | The same P exclusion for literal orbit196 |

The first three endpoints explicitly require a positive seed n and a supplied canonical representation of orbit n t. The literal196 endpoint instantiates n with196 and supplies its positivity proof. No seed switch, first-hit assumption, early-time claim, or global nonpalindrome conclusion appears.

## Same-row and clock checks

At each predecessor step, canonical_exists is applied to the actual value orbit n (t-1), with positivity proved by orbit_positive from the original n>0. This creates a canonical representation of the actual immediately preceding orbit value; it does not introduce a substitute integer or a merely prefix-compatible word.

The supplied current row is preserved in each classifier call. Each newly obtained predecessor witness is then used unchanged in the next numeric exclusion. Specifically:

- R7412 at t>=3 uses the SAME S(t-1) in the R-to-S wrapper and the terminal S3125 exclusion.
- QTarget at t>=4 uses the SAME R(t-1) in the Q-to-R classifier and the R7412 exclusion.
- P5415913/14 at t>=5 uses the SAME Q(t-1) in incoming-growth derivation, the growing-P classifier, and the QTarget exclusion.

The decremented-age guards are respectively t-1>=2, t-1>=3, and t-1>=4. Every supplier that needs t>=1 receives that bound. Saturating Nat subtraction therefore cannot silently replace an intended predecessor with an unrelated time-zero state.

## Width and profile checks

For R7412, the original Prefix includes L>=3. The checked supplied-row inverse returns L>=5 and N=L. Those facts establish the source Prefix width before the S3125 exclusion is applied.

For QTarget, the explicit width L>=5 is passed unchanged to the Q-to-R classifier. QTarget is exactly Q0=14, Q1=9, Q2=5 plus TailCase(Q3,Q4), covering (4,9), (4,18), and (13,18). The classifier receives the actual fourth and fifth coefficients of that same supplied Q. Its N=L>=9 result justifies the earlier R prefix width. No tail case is omitted or recombined.

The profile projections are correct: SourceProfile after terminal carry0 has first three source coefficients3,12,5; NongrowingProfile after terminal carry0 has first three source coefficients7,4,12. The uses of .2.1, .2.2.1 and .2.2.2.1 select those exact fields.

For P, incoming growth is derived from the already checked436 theorem using the actual first three columns5,4,15 and age>=3. The projection hIncoming.2.2.1 is precisely the actual terminal carry1 of the supplied Q. Thus the final exclusion has no extra growth assumption. canonical_supplied_growing_q_profile receives the complete five-column P word, both z alternatives, the same q/p witnesses, and that derived carry. Its source-width bound N>=8 supplies the QTarget theorem's width requirement.

growing_profile_q_target covers all four growing-profile branches: the three z13 branches and the z14 branch. The latter shares one coefficient target with z13 while retaining a different carry profile upstream; the QTarget exclusion legitimately covers both because it excludes every actual row with that target.

## Exact literal196 binding and scope

decimal196_after_five_no_p5 is a direct application of numeric_after_five_no_p5 with n=196. The same t, p, L, z, canonical witness, width premise and tail alternative are passed unchanged.

The result excludes the two named five-column families after age5. It does not prove or disprove P196, close every first-palindrome branch, assert occurrence of any retained profile, or claim exclusion before its stated age. Those broader claims are absent from the formal statements.

## Review limits

No mathematical or source revision is requested. No supplied theorem was reproved. Native-stage custody remains with the root; only the existing compile receipt and axiom output were inspected during this review. The statement review applies to the exact source identity above.
