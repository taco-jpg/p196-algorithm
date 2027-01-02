# Further shifted-overlap gates and role arithmetic

This is a scoped extension of the main shift-overlap checkpoint. It does not supply a decimal Lychrel seed.

## Exact duplicate-overlap role

With the same variables and widths, use complemented low cap \(V=(B-1-U)S+r\), so the literal word is now \(J\mid U\mid W\mid U\mid\overline r\). Put \(T=U+R_k(U)+1-B\). Direct padded reversal gives \(D=(R_p(r)-J)B-T\), \(E=-TS+r-R_p(J)\). Let \(l=[E<0]\), \(h=\lfloor(W+R_m(W)+l)/Q\rfloor\).

If \(h=[r<R_p(J)]\), the exact block update is
\[
J_*=J+S-R_p(r)-(1-l),\quad
r_*=r-R_p(J)+hS,\quad
U_*=U+R_k(U)+h-lB,\quad
W_*=W+R_m(W)+l-hQ.
\]
The U/W blocks exchange the two carry bits. At G with nonempty U, let \(\kappa=U_*\bmod10\), drop one U digit, prepend \(\kappa\) to W and prepend \(9-\kappa\) to r, increasing p and m by one. A peel dropping last J digit a and leading r digit b preserves duplicate overlap when W endpoints are \(9-b,a\), then creates overlap \(a\,U\,(9-b)\). The same full-width algebra and literal concatenation establish these identities. The duplicate role does **not** have the main shared-overlap unconditional guarded-step safety property.

`duplicate-validate.js`, exact blob `cf1106b6731da3ed877798770206c6318475b59e`, checks 96,060 candidate states, 44,316 guarded literal steps and 2,781 exact peels, with 40,129 nonpal successors (4,187 pal successors), and skips 4,456 empty-overlap G boundaries. Independently matching Node replay.

## Exact T4 full-domain inverse-cover obstruction

For the specific internal U/W cycle stated in the main checkpoint (U40/W6, F,G,F,G, true head raw pair prefix [8,11] returning unchanged, actual appended raw pair6), form the entire temporal carry relation from each source external word to its actual target external word. No stationarity is imposed. Image words have exactly one more ordinary paired symbol than the source. The finite relation has 13,333 reachable states/258,248 arcs, coaccessible 12,074/233,205, one true terminal port stack. Let L be its exact source domain.

An inverse self-cover of an unbounded actual source language, modulo finitely many roots, would suffice for existence: every target has one actual nonpal predecessor one pair narrower; repeated backward choices terminate at a uniformly finite set of roots. Deterministic original forward iteration from at least one fixed finite root then has arbitrarily long safe prefixes, hence is infinite nonpal.

The natural full domain L does not have this property. Its difference from its one-macro image includes ALL words
\[
[8,11,13]\;0^{n+1}\;[5,13,6]\qquad(n\ge0).
\]
Exact reverse NFA subset certificate: after reversed prefix (6,13,5,0), the domain subset has 832 states, image subset is empty. Another 0 preserves both subsets exactly. Reading the reversed suffix (13,11,8) yields a domain subset of size834 containing the actual head root, image still empty. This is independent of any capped subset exploration. It excludes only the natural full-domain self-cover, not a regular sublanguage or another variable-time relation.

The unique uniform scalar6→6 temporal stock self-loop has port stack (0,33,0,33). Its shortest head-side cap has length6. All38 shortest paths produce61 distinct source/output cap words; their complete transition graph has empty greatest recurrent/live set. This excludes the structurally shortest cap sublanguage for that scalar6 loop, not arbitrary cap words or nonstationary multi-stock grammars.

The exact checker `inverse-cover.js`, blob `7154b053b9c27fba64610836aa9975cdbad8ceba`, reproduces the complete relation, small pumping-difference certificate and shortest-cap graph. Root independent replay passed.

## One exact rank-growing periodic inner motif gate

Under shared overlap, an actual G can append neutral external pair9 and reabsorb it into the front of U if J* last digit equals the new r leading digit \(\kappa=U_*\bmod10\). This cancels the p growth, restores the U width by right-rotating \(U_*\), and increases W width by one. This is genuine rank growth, not a timer with preloaded depletion. For literal full W of period3 (from its low-index end, with the actual width residue modulo3), cyclic borrow/carry is unique, because the reflection has a fixed digit pair whose coefficient is even, hence not9. F produces the next motif at the same width; G must prepend exactly the next motif digit to keep the whole W period. U2 regulator is the signed two-digit difference and its true Uhat update/rotation, with l/h fixed by that actual motif carry. The complete nonconstant-motif graph has 26,730 states, 12,460 arcs and empty greatest existential live set. This excludes that one p3/U2 regenerative construction only.

The exact `p3-growth.js` checker (blob `18bdacc3c87f908c60a3488175e6f07b1c40a664`) was independently replayed. No larger motif or cap width, no additional temporal scan, and no extrapolation are claimed.
