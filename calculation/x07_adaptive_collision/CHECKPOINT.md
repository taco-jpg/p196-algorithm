# X07 two-neighbor research checkpoint

Source branch: `research/x07-adaptive-zeros-5c8c105226cc`. P196 remains UNRESOLVED.

## Established boundary

Source `00886692c97c16b1e305ec40735a494a4a2ade2b` passed run51530843678/job159256552820:28 modules,28 fresh official kernel replays,142 endpoint audits. The actual theorem is `integer_return_predecessor_charge`: for r>=20,m>=1,s>=2, T^m(N_r)=N_s implies6r+13<=5s. Full receipt and source intake are permanently saved in this branch. Main integration remains f86's lane.

## New actual work saved here (pending this gate)

The complete joint outer/near/far graph has6,498 states and25,992 edges. Exact integer potential H in[0,28] satisfies candidate7*E+H(next)<=H+17*g, with E=2*(1-g)*entry+g. LP proposed the ratio; an independent exact integer shortest-path check verifies every edge. FrontPairPotential.lean contains the full table and ordinary kernel-reduced finite proofs, including H>=14 at every nongrowth consuming boundary. FrontPairOptimal.lean retains a27-edge cycle with17 erosion and7 growth and a symbolic signed-potential lower bound. FrontPairActual.lean supplies exact physical near/far normalization for source span>=2. FrontPairInitial.lean supplies phase16 q6=8 and q(r+1)=13. FrontPairCycle.lean eliminates the old scalar saturation itinerary. All code/data/generators and source pins are preserved alongside this checkpoint; no LP result is accepted as a theorem.

The preceding32-module run51533336776 failed Shape's bounded lemma only: a rewrite changed the digitAt term in membership but not in the goal. This exact mismatch is fixed. Its available dependency artifact was source/hash checked and used to recover missing local baseline objects; this is not kernel acceptance. The local TwoPredecessor compiler passed but its independent replay hit1200s wall timeout, retained as a failed attempt.

## Active unresolved obligations

The physical singleton adapter and total live-gap budget are now saved as FrontPairSingleton, FrontPairBudget and FrontPairLive. Their proofs remain pending this gate. A consuming singleton is paid by the old H>=14 finite lemma. FrontPairReturn attaches that trajectory to the verified regular return/predecessor API, with candidate ordinary endpoint41*r+51<=34*s (r>=20,m>=1,s>=2) and excluded shifts34*c<7*r+51. The old verified6*r+13<=5*s bound remains available and is stronger for some small parameters. No new result is established until this43-module/195-endpoint gate passes. The shape owner has a saved actual two-step predecessor positivity proof covering both overflow branches; it remains outside this registered tree until its source is ready. No ordinary lift of either relaxed critical cycle is inferred. Larger return targets, source entrance, renewed guards, uniform safe closure and seed196 connection remain unresolved.
