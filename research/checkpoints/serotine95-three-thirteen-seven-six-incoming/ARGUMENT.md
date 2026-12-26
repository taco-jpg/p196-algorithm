# Three-thirteen exclusion and seven-six affine predecessor

Status: source-only; genuine independent review and native verification remain pending. The paired source and audit origin is `3f115a5e5785c1ecdc698727286893b4916f549a`. No occurrence of any listed row, no global P196 decision, and no native result is inferred.

## Exact public scope

The first endpoint takes a supplied canonical row of the original 196 orbit at positive time, width at least five, and folded prefix `[3,13]`. It concludes false with no third-column premise. The second takes the SAME original row at time `k >= 2`, width at least five, bit `b <= 1`, and prefix `[7,6,11+5*b]`. It returns its actual predecessor at time `k-1`, the full width and all-column transition, and the growing prefix `[16,9,1+5*b]` with exact carry arrays.

## Standalone wildcard exclusion

The structural predecessor construction retains a canonical witness for `orbit 196 (k-1)`; it does not substitute an arbitrary admissible fixture. If that predecessor is nongrowing, the exact low/high scalar equations at columns zero and one force its prefix to be `[1,16]`. The accepted public `Actual196OuterOneGlobal.actual196_outer_one_tail` applies to that same canonical row and bounds its second column by ten, a contradiction.

If the predecessor is growing, its outer column is twelve. The already accepted generic small-head bound gives output second at most `3+9=12`, contradicting thirteen. This removes the nongrowing and growing possibilities without constraining the current third column. The nearby FiveNineNine private theorem has a third-column premise; it is not substituted for the new wildcard endpoint.

## Selected growing predecessor

For an actual `[7,6,11+5*b]` row, a nongrowing predecessor would have prefix `[3,13,*]` at unchanged width. Its time is positive because `k >= 2`; the first public endpoint therefore excludes it on the same witness.

The remaining growing predecessor has outer column sixteen and low carry one. At the second column, the delayed residue is six or seven. Output six forces the reflected bit to zero, the predecessor second column to nine, the next low carry to one, and the next reflected carry to zero. At the third column, the exact backward quotient and emitted residue give `p2=1+5*b` and next low carry zero. The retained next reflected bit is the actual value `carry p (L-3)`, bounded by one. Thus low cuts are `[0,1,1,0]` and reflected cuts are `[1,0,0,h]`.

Only the changed third-column scalar is new. Its explicit finite diagnostic covers152 assignments, four satisfying antecedents and zero failures. This diagnostic is not a kernel proof or an old scalar census; the Lean scalar proof uses two bounded bit cases and explicit conjunction construction.

## Small widths and carry collisions

The structural predecessor has `L >= 4`. At `L=4`, reflection identifies its second and third columns, requiring `9=1+5*b`; this contradicts `b <= 1`. Consequently `L >= 5` and `W=L+1 >= 6`.

At `L=5`, the central third column must be even. This forces `b=1`; the reflected third cut is the same cut as low two, so `h=1`. This boundary survives in the theorem. When `b=0`, it is excluded and the current width is at least seven. At `L=6`, the reflected third cut is the same cut as low three, hence `h=0`.

## Reuse and remaining composition

Fifteen whole private declarations are literal copies. Eleven come from accepted NineNine, ElevenOne and ThreeFour sources; four come from the genuinely reviewed FiveNineNine source, whose native status remains pending in these bindings. Their whole bodies, origin hashes and saved source-acceptance records are preserved. The only imports are Foundation and the already accepted Global module. No source-only predecessor chain is imported.

Root95 supplied the initial exclusion and selected-growth suggestion. Incoming formalized the exact scope and width boundaries. R126 retains the separate `[16,9,u<=7]` continuation. Later composition requires its actual public theorem and time guards; it is not included here.

## Reproduction

Run `node reproduce_author_checks.js` in this checkpoint to reproduce saved-text/API/reuse checks. Run `node NEW_SCALAR_DIAGNOSTIC.js` to reproduce only the new152-assignment scalar diagnostic. It is not invoked by the author-check reproducer. No Lean, official checker, original object intake or ref operation was performed in this source lane.
