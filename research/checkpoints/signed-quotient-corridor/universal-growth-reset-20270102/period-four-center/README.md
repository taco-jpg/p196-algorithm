# Period-four residue-switching reset bulk with a genuine eight-epoch center

This checkpoint isolates a positive moving-center construction for the original universal growth reset, not a complete decimal Lychrel seed. It differs from earlier four-clock moving-center stocks and from the constant digitwise-ternary support obstruction.

Use D of true width M as the quotient in W=11D. If W has true width M+1 and genuinely grows, then the next actual Y=A(W) has width M+2 and A(Y)=11D', with D' of true width M+1 by the existing universal growth reset. The intended architecture has this last step flat, so the actual repeated calendar from W is GF and each epoch increases D width by one. It is sufficient to construct a finite admissible exterior and center compatible with the recurrence; the finite literal starting numeral can be W=11D itself, without hypothesizing any earlier growth of another integer.

## Exact alternating residue bulk

Write D's ordinary reflected pairs in LSD-side, MSD-side order (x_i,y_i), indexed outside-in. At ordinary physical W pair i the unnormalized multiplier sums are x_i+x_(i-1), y_i+y_(i-1). Normalize the first in the increasing-i direction, the second in decreasing-i direction, with genuine binary decimal carries. Their literal digit sum is q_i. Normalize q_i again in those two directions; if the actual source W grows, the next reset pair in D' is
    (q_i-9*h_i, q_i-9*l_i)
where h_i and l_i are the high-outgoing and low-outgoing carries of this W reverse-add. This is precisely the existing exact growth reset formula using actual width, not arithmetic modulo a padded length.

The following four spatially-periodic paired tiles form an exact fixed-coordinate temporal cycle under that calculation:
|Phase|Low x|High y|before-G W raw q|after-G raw r|
|--|--|--|--|--|
|B|5,4,4,5|5,4,4,5|0,9,18,9|10,10,8,8|
|C|0,0,9,9|0,9,9,0|1,1,17,17|9,2,9,16|
|E|1,1,8,8|1,1,8,8|9,6,9,12|2,16,16,2|
|H|9,6,0,3|0,6,9,3|5,13,13,5|10,9,8,9|

Each row uses cyclic literal carry normalization on its own four-column word. There is a strict reset (a sum not equal to9) in every multiplier and growth row, so cyclic carries are uniquely determined and extra complete periods cannot change them once the adjacent boundary cuts are matched. The after-G row uses the genuine one-column high-position delay: r_i=(q_i+l_in-10l_out)+(q_(i-1)+h_in(prev)-10h_out(prev)). Its following F paired sum equals the next table's q row. This is a nonconstant residue cycle (some interiors all multiples3, others not), thus not excluded by the earlier all-ternary support theorem.

## Actual true-center cycle

The center calculation is done on an eight-pair suffix of the genuine D tile, not a padded fake center. Let n be the number of ordinary pairs of D and let the suffix begin at index s=n-8. All spatial offsets are fixed-coordinate mod4. For an even old D, the multiplier literal center coefficient is x_(n-1)+y_(n-1), exactly one column. For an odd old D with actual center c, the two literal central columns are x_(n-1)+c and y_(n-1)+c. In both cases first normalize the literal multiplier from the genuine periodic low carry at s, obtaining W's central segment. Form the actual symmetric raw row on that segment from its true reversal, then normalize the original growth operation starting with the genuine periodic low growth carry at s. The reset formula q_i-9*reflected outgoing gives the next D' segment.

The exact finite certificate simultaneously checks that the high outgoing multiplier and growth carries at the **outer** end of the suffix agree with the periodic profiles, and that the first full q period is unchanged. Because each of the periodic multiplier/high, multiplier/low, and growth/high, growth/low patterns contains a strict carry reset in a whole period, these exact equalities isolate the suffix from preceding arbitrarily many identical full periods. No choice of a different terminal digit outside the actual center is allowed. Thus whenever the exterior really provides the intended tile and ports, the following entire center cycle survives, including at actual width growth:

|Old phase|n mod4|D parity/actual center|New phase|new n mod4|new parity/actual center|
|--|--:|--|--|--:|--|
|B|0|even|C|0|odd 0|
|C|0|odd 0|E|1|even|
|E|1|even|H|1|odd 6|
|H|1|odd 6|B|2|even|
|B|2|even|C|2|odd 9|
|C|2|odd 9|E|3|even|
|E|3|even|H|3|odd 3|
|H|3|odd 3|B|0|even|

For the even-D rows, the intermediate W true center and the original growth (incoming,outgoing) carry are respectively (0,1,0), (3,1,0), (9,0,1), (6,0,1) in table order. The reduced centers are 0,6,9,3, exactly q_center-9*outgoing. For the odd-D rows a new ordinary pair is produced, matching the corresponding predicted next tile position. After eight epochs the actual D width has grown by eight and the number of ordinary pairs by four, returning to the same spatial phase; the original calendar has sixteen clocks and eight genuine G.

The separate executable checker independently normalizes the two directions, verifies the whole periodic loop and true-center suffix outputs, and checks sixteen literal controls with actual D half counts 12+nmod and 20+nmod. In those controls only the first TWO pairs were replaced with matched8 to make the tested W lead9/end8 and genuinely execute G then F; this artificial outer collar is **reinitialized separately for each control**, not an actual temporal return. Literal controls therefore validate the center and physical width, not an all-time orbit. All sixteen W, Y and next W controls are nonpalindromic and reproduce the last four target pairs and actual center.

## Missing exterior, exact immediate restriction

A complete construction would need one finite exterior returning after sixteen original clocks (or a multiple) matching the body at a fixed ordinary cut, with all W heads17 (e.g. D leading/units8 and top multiplier carry1). Then each W would have leading9, units8, each G output leading1, units7, and every actual reset/width transition would be nonpalindromic; the verified bare center cycle provides the replenishment. A true-width finite W with this exterior, sufficiently many tile periods and a matching center would be a genuine all-time seed.

However no such exterior has been established. The existing temporal_cap_certificate.md all-depth eight-clock reachable graph forbids every four-edge spatial cycle under its fixed-clock return, so an eight-clock fixed exterior cannot join this body. Our intrinsic center needs sixteen clocks, not the already excluded four-clock moving-center case. The immediate one-column collar between the known mandatory strict-GF first-three profile and this bulk also fails at all sixteen time/spatial alignments by exact local carry compatibility (no width sweep). The sixteen-clock exterior remains the separate unresolved target, not implied by bare center isolation. No Lychrel existence claim.



### Direct raw-W center consumer

The additional independently checked raw_center_cycle endpoint verifies the full W ordinary q tile all the way to its genuine true center, not just its next D. In raw W coordinates the cycle is:

    B half0 (mod4), odd, actual center0
    C half1, even
    E half1, odd, actual center3
    H half2, even
    B half2, odd, actual center9
    C half3, even
    E half3, odd, actual center6
    H half0, even
    B half0, odd, actual center0.

Here half is the count of ordinary reflected W pairs, not its quotient D's width parameter. This is a direct conditional folded-root consumer: an exterior with exact periodic strict-GF raw profiles can be attached to this tile, and a positive finite initial numeral realizing the resulting full raw word and true center may be selected canonically. That numeral need not first be proved to have been a growth-reset image. Its W raw word and actual local carry ports coincide with the verified physical suffix, so the original G and F yield the same next center and body, with the exterior supplied by the independent cap. The missing exterior is a real mathematical condition, not supplied by this new endpoint.

Verification receipt: exact [GrowthResetPeriodFourCenter.lean](GrowthResetPeriodFourCenter.lean) blob 9d8d6b9ba70f11685a376c45da09e94f0df50dda passed strict Lean 4.19.0 and official lean4checker, both exit0. All three printed local endpoints bulk_loop, true_center_cycle and raw_center_cycle are axiom-free. The arbitrary-stock and actual width/growth conditional adapters in this note remain paper arguments; no original-definition full exterior proof or all-time theorem is asserted.
