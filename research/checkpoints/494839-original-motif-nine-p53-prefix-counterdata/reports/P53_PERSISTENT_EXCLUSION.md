# Persistent P53 Opp-nine architecture exclusion

This is an independently numerically replayed, exact finite-state/arithmetic conditional result, NOT a general decimal Lychrel exclusion and NOT a Lean kernel certification.

**Theorem (scoped):** no actual finite positive decimal reverse-and-add orbit can retain indefinitely the exact 12-clock P53 exterior prefix (cut at J=54, as in leading-defect-audit.js) followed by a nonempty ordinary Opp-nine stock and its genuine centered residual. The residual may be arbitrarily wide initially, may change width, and may erase different numbers of leading defects at arbitrary permitted clocks. The proof is not restricted to a stationary collar.

## 1. Bounded residual and eventual normalized recurrence

Use the preceding README and segment-debt-potential.js. Under the persistent premise, let D be the number of actual decimal digits from the first strict raw pair q!=9 through the true center (if no strict pair remains, the residual is only the true center or empty). The exact two-column segment debt potential proves

D_t <= max(D_initial,6)+12.

The P53 cut waveform and actual Opp9 loops detach the residual from the numerical length of its outer stock. A normalized residual carries only phase t mod12, its remaining folded raw q word beginning with a strict non9 (or empty), and literal center digit z (or none). Its update is deterministic from these data and the fixed physical exterior port, and every step has genuine low/high carries and true terminal. The set of such states of bounded D is finite. Hence a perpetual persistent-stock orbit would have an eventual periodic normalized residual cycle, despite its full integer growing. In a normalized cycle there are genuine G events, and D must be restored by F erasure of leading raw9 pairs; no G can erase a leading strict pair (nor erase a newly born pair when the residual was only a genuine Opp-centered odd digit). Thus a minimum D on such a cycle is attained immediately after an erasing F.

## 2. Tight large-cap control and uniform hub gate

If the normalized periodic cycle has D>=8 everywhere, it always has three ordinary inner pairs beyond its leading strict pair. Its exact first-defect segment path is in the live oneclock graph. On a closed cycle, actual total debt is0. Every actual segment weight is at most its stored macro-edge maximum, which is at most V(target)-V(source). Summing on a closed cycle forces equality in all these inequalities; hence the cycle follows tight macro edges and actual maximal segment weights.

The exact tight postprocessing in tight-third-compatibility.js yields one recurrent SCC of8 front roots and13 edges. Retaining the second raw inner pair at each post-erase root, and enforcing the third pair's complete temporal profile and output across the moving one-pair erase, gives a 152-state overlap graph with381 edges and21 live vertices. Its UNIQUE recurrent SCC has13 vertices and30 edges, exhaustively checked against the hub tags:

H=(phase11, normalized leading defect3, inner high/units0/9, second raw3).
A states at phase8 have leading defect4, inner endpoints (4,4) with second raw2,3,11,12 or (9,8) with second raw2,3.
B states at phase10 have leading defect6, inner endpoints (0,1) with second raw9,11,12,14 or (1,2) with second raw16,17.
Edges are H->each A, A with second raw2/11 -> each of the four first-type B, A with second raw3/12 -> each of the two second-type B, and each B->H, no other recurrent edges. There are exactly18 hub branches.

The original maximal no-erasure segment length13 (so segment length<=14), phase differences, and exact tight weights force H->A length9, A->B length2, B->H length13; each erases exactly one pair. Thus every actual large-cap periodic path repeats H every24 original clocks with three erasures and six G. The absolute leading pair is erased at ages8,10,23 from a hub at age0. At the next hub, the absolute first six folded sums must be [9,9,9,13,9,3], with the fifth pair's actual last emitted high/low digits0/9.

The uniform-hub-prefix-gate.js checker simultaneously compiles ALL18 allowed tags, not individual branch scans. It uses original F/G equations on each of the first six absolute ordinary columns, forces precisely the leading strict/erased positions, the hub boundary data, and A/B endpoint and second-sum constraints. It imposes NO whole-cap fixed point equality and no assumption on unobserved interior beyond the six pairs. For each cut, a tag mask represents the union of exact compatible histories with that same complete chronological physical cut; union of masks retains every possible particular tag. Backward temporal viability only prunes impossible local q trajectories. The exact cut counts are [4,4,128,384,2596,0], 2,820,472 work, no resource cap. This excludes all actual hub returns with at least six ordinary cap pairs, so D at a recurrent hub is at most11.

Hence every perpetual normalized periodic cycle intersects one of:
* small intrinsic residual D<=7 immediately after an erasing F;
* the exact phase11 hub with raw prefix [13,9,3] and D in 8..11.

This is a uniform finite return set, not a cap-width sweep. By the proved debt bound, after such a state every perpetual realized residual has D<=23.

## 3. Exact maturation congruence and root count

Any actual orbit with endless P53 growth has encountered even width; then its next integer is divisible by11 (even-width reversal negates modulo11), and divisibility persists thereafter (odd-width reversal equals modulo11). For odd true width the alternating sum over folded raw q plus the literal center (one center digit, not doubled) equals the integer residue modulo11. The actual length54 P53 prefix has alternating sum1 modulo11 at ALL12 phases (verified in finite-return-selector.js). For a following Opp-nine stock of any length parity, this forces the centered cap's alternating sum to be10 modulo11: with even stock the equation is 1+C=0; with odd stock it is 1+9-C=0.

Use this exact maturation constraint on odd-width candidates, and the true physical center carry test on all candidates. For the small-return states retain only the nine phases after F (the three post-G phases cannot be minima attained by erosion). The resulting exact candidate count is58,941. For hub D8..11, include all valid raw words beginning [13,9,3], with true literal center or none, even permitting alternate digit splits of the raw hub; this safely overapproximates the true high/units0/9 hub. Exact count725. Total59,666 return roots.

## 4. Complete actual finite-return selector

The attached finite-return-selector.js uses the exact deterministic local centered arithmetic, not an arbitrary inward carry:
* Starting with true low carry c_t, compute low carries through every cap pair.
* At an even center the inward high carry equals final low carry; at an odd center use literal center z, outgoing high floor((2z+low)/10), true center output mod10.
* Compute all high carries backward; require the outgoing high at cap boundary exactly1-c_t.
* Emit original paired digits; F sums their low/high digits, G uses the preceding high pending digit (initial pending9c_t from the Opp-nine stock), and handles actual center birth/pairing.
* Remove leading output9 pairs, require next true boundary/center, and use the proved D<=23 and odd maturation congruence for a perpetual candidate.

This is exact local reverse-and-add on the actual folded raw sums and true center. The verified P53 exterior and Opp-nine loops supply the prefix and pending digit; any real cap cycle would lift to a finite positive integer with an arbitrarily long finite initial Opp-nine stock, growing that stock under repeated cycles and nonpalindromic by the exterior's odd pair-sum witness. The script includes literal original BigInt cycle verification if such a cycle is found.

From every finite return root, follow this deterministic map until next return root, known merged outcome, physical invalidity, exclusion by necessary bound/congruence, or a repeated normalized state. A physical perpetual periodic cycle must intersect the finite root set above. Rejecting width>23 is justified by the debt theorem for any perpetual continuation from a root; rejecting a mature odd incongruence is justified for any eventual periodic witness. Memoized merges do not alter actual deterministic transitions. Resource caps 20million clocks / 100000 root+cache vertices were NOT reached.

**Complete result**: 59,666/59,666 roots exhausted, 83,676 actual centered clocks, 24,010 memoized transient outcomes, no cycle. Independent replay of exact immutable source confirmed the result.

Thus no perpetual actual orbit exists under the stated persistent P53 prefix + Opp-nine stock premise. This does not show that a P53-looking finite prefix cannot occur on a Lychrel orbit, nor exclude trajectories whose exterior clock changes, whose stock disappears, or any other constructive arithmetic architecture. It is a conditional all-width elimination of this specific dominant persistent-stock branch, leaving the general decimal Lychrel existence problem unsolved.

The earlier selected third-profile helical trial (exact blob6e706711052c53d7e770e47437e66ca8fb9a03c2, 604 work) excluded only that chosen profile; the uniform gate and finite-return proof above are substantially stronger and do not rely on that selected trial.
