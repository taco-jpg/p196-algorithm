# P53 persistent Opp-nine: bounded centered-defect debt

This is a conditional all-width structural reduction in the original decimal reverse-and-add arithmetic, NOT an existence proof and NOT an exclusion of all P53 bounded centered caps.

## Exact exterior and local leading defect

The independently reproducible P53 prefix table is generated from the auxiliary skew seed specified in the existing rank-contact packet. At cut J=54, q53=q54=9 throughout an exact 12-clock period, with physical low/high carries (c_t,1-c_t), where

c = 100101011010,  g = 100010001000.

The genuine outer prefix returns exactly and each phase has an odd raw digit-pair sum, hence every full integer realizing this prefix is nonpalindromic. The verifier reconstructs original low/high port equations directly; the auxiliary map is used only to produce the finite table, not substituted for original reversal.

Assume an actual positive finite orbit indefinitely realizes this phase prefix with a nonempty ordinary Opp-nine stock, followed by a centered residual. Define D as the number of true decimal digits from its first strict raw q!=9 pair through the center, including the leading strict pair. When there is no remaining strict pair, the residual is only the true center or empty. All assertions below are conditional on the persistent exterior/stock. F/G cannot create a new strict defect farther left inside the Opp stock. At G the first strict defect persists at its old absolute folded index; at F it either persists or becomes9, in which case one or more pairs are erased from the residual. Thus a G adds one to D, an r-pair erosion subtracts2r, and all other clocks leave D unchanged.

At the leading strict pair, put e=1-c and x=q-10e in 0..8. Its next low carry equals e. Let the inner suffix start with high/units digits a,u (when ordinary) and let k be its inward high carry bit. Then f=floor((a+u+k)/10) is the high outgoing carry at that suffix cut. At F the leading defect outputs 2x+c+f. Output9 erases it; otherwise its category must match next c and x becomes output mod10. At G it flips category and preserves x. The exact whole padded inner integer S=K+R_D(K)+e has overflow f (using the width of K, which is D-2); F reduces modulo its radix, and G prepends x+f, so the new padded K equals x·radix+S.

The 108-state graph on phase and x (allowing arbitrary f) has a unique infinite no-erase cycle x=6,6,3,6,4,4,0,1,3,3,6,3. However the exact 1200-state inner endpoint graph on that cycle is empty even existentially over arbitrary inward carry k. This already excludes a fixed immortal leading defect followed by an arbitrary ordinary suffix. The accompanying audit also checks two specific positive relaxed endpoint debt witnesses: the first reset 0/2 is physically impossible for any F-output pair; the corrected 1/1 reset fails when the exact following second column's whole finite profile is enforced (all surviving paths output 9/0 there instead). This does NOT imply an extra erased pair, since the preceding new leading pair may be strict.

## Complete finite segment graph, no positive debt

For D>=6, there are at least two ordinary pairs inside the first strict defect. Track the finite front state (phase,x,a,u), not the remaining cap width. A oneclock overapproximation explicitly computes physical endpoint output at a one-pair erase using the next pair's low/high carry bits; if two or more pairs erase, conservative arbitrary reset with weight at most -4 is allowed. Every genuine step retaining a sufficiently long cap is represented, and the weight is an upper bound on the true change in D. G weight1, ordinary F weight0, single erase -2.

The oneclock greatest infinite-path set has 930 states; its complement of 9882 vertices (including auxiliary unused reset nodes) is a directed acyclic graph, with checked maximal cumulative debt4. Within live ordinary states the graph of NO erase edges is acyclic, maximal path length13. Thus any segment with no erosion before its final erasing F is finite; length at most14, at most four G clocks.

Compress these segments between post-erase front states. Retain only 720 actual possible live post-erase vertices. During an uninterrupted segment, propagate the second ordinary pair exactly in time (all its genuine inward choices), using the first pair's actual emitted carry and pending digit. At the final erase:
* If old first inner pair's output is strict, it becomes the new leading defect, and the second pair's actual two output digits give its new suffix endpoints (one erased pair).
* If it is9 and second output strict, at least two pairs erase; the new suffix endpoints are restricted by the actual third-column immediate F carry relation.
* If both are9, at least three pairs erase; conservative arbitrary reset with weight at most -6.
The vertices do NOT include a guessed cap width; the second pair is a transient exact local witness inside a segment. For a given segment state (front, second raw sum), a higher accumulated weight dominates a lower one because all continuation transitions depend only on that state; retaining maximal debt is sound for upper bounds. Each macro edge stores the maximal allowed debt for its endpoints.

Complete results: all720 roots expanded, 93,386 work, 24,680 macro edges, no resource cap. No positive-weight directed cycle exists. A zero-weight relaxed cycle exists (24 clocks, three single erasures), not an actual certified orbit. An explicit integer potential V in {0,1} is checked against EVERY macro edge w, with w<=V(target)-V(source). Two relaxation rounds suffice. This gives a path upper bound of one accumulated debt between any live post-erase states.

Consequently any actual excursion with D>=6 has a conservative growth bound of +12 relative to entrance. Before first live post-erase state at most four G; the erasing step costs at least2, so the first root is at most entrance+2. Subsequent root-to-root debt <=1, and each in-progress segment adds at most four G. A departure from the live oneclock set adds at most1 more, and the dead acyclic suffix adds at most4. If starting/remaining dead, its bound is already <=4. If the physical cap falls below6, the next large excursion enters at D=6 (G changes by at most1). Therefore under the persistent P53 Opp-nine premise,
    D_t <= max(D_initial,6)+12
for all t.

This is a finite centered-width reduction, with the bound dependent on the initial cap. It is NOT a uniform width bound independent of the seed. Because the actual normalized cap dynamics under a fixed periodic exterior is deterministic and has finitely many physical words of bounded width (true center/parity included), any perpetual persistent-stock orbit must eventually enter a periodic normalized center regime, or pass through the small intrinsic cases. Excluding or constructing those periodic regimes with arbitrary intra-macro erase history remains necessary. The two-column segment graph is an overapproximation; neither its zero-cycle witness nor the relaxed oneclock positive witnesses are all-time actual seeds.
