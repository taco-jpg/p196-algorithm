# Separate stronger actual [10,13,7] fourth bound

Status: complete source-only candidate Lean/audit, distinct genuine review and actual compilation pending. The earlier f2a62 fourth>=12 source and its author seal are unchanged.

## Formal target and same-witness proof

The single public theorem actual196_ten_thirteen_seven_fourth_ge_seventeen retains eight explicit arguments: k,W,d,hcanon,hW,h0,h1,h2. It assumes the canonical actual orbit196 row has width W>=5 and first columns[10,13,7], and concludes fourth>=17.

Assume the fourth U<=16. The first same actual nongrowing predecessor p is [5,6,13,X]. NgCell X 1 1 U and its bounded outgoing carry yield X<=17. The same p has a same-width nongrowing predecessor q=[2,13,6,Y]; NgCell Y 0 0 X and X<=17 imply Y<=8. The same q has a same-width nongrowing predecessor r=[1,6,13,Z]. NgCell Z 1 0 Y and Y<=8 give Z<=3. The existing public actual[1,6,13] lower bound applies to this exact r and gives Z>=7.

The first-three-column profiles and all growing exclusions remain the literal established arguments. All canonical clocks, complete joins, unchanged nongrowing widths and low/high carry vectors are retained. Index0..3 fit proofs are obtained before opening the predecessor existentials; the fourth bound is rewritten separately through each exact actual join.

## Boundary and scope

The third cell's possible Z=9 wrap emits Y=9. It is eliminated only by Y<=8. At the weakened boundary U<=17, this proof no longer excludes the retained wrapped alternative; no assertion excluding original fourth17 or18 is made. No finite enumeration, numerical orbit extension or old proof suite is used.

Nineteen private helpers are literal from b25413 and f2a62. The three scalar declarations have only their stated thresholds changed, and the three incoming profiles retain their complete first-three-cell argument. The final actual proof has the same predecessor/witness structure and closed terminal contradiction. CONSTRUCTION_FRAMES preserves every complete before/after declaration and its exact inverse.

## Supplier status

Task30 source fc076 is the separate four-wrapper by_cases/False.elim compatibility successor of8c71. Its public lower-bound proof/types and original audit are literal, but fresh independent review and native verification remain pending. This source does not treat historical18d790 as approval of current bytes. The accepted Foundation and Prefix utilities are reused without replay.

Root's preliminary stronger-target consultation is disclosed. Current source publication does not close the global first-palindrome reduction or make the finite escape cover a closed invariant.
