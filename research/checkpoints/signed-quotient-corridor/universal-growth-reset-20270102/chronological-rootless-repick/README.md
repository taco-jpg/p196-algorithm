# Rootless same-next repicks in arbitrarily long literal growth histories

2027-01-02. Scope: exact bounded-edit obstruction to chronological-history weights that retain all initial digit-split representatives. This is not an obstruction to arbitrary adaptive weights on reachable endpoint states, and not an existence proof.

## Literal orientation lemma

Write A(n)=n+rev(n), with ordinary canonical decimal width. A nonpalindromic positive y with leading digit at least 2, nonzero units digit, and y<rev(y) has no A-predecessor.

Indeed a genuine growing image starts with digit 1. For a flat image, consider an exterior cut (l,h), inner cut (L,H), symmetric old raw pair coefficient q, and normalized low/high output digits a=q+l−10L and b=q+H−10h. Every carry is 0/1 and output digit in 0..9. Starting exterior cut (0,0), b=q+H≤9 implies q≤9; a=q−10L≥0 forces L=0. Hence b≥a; when equal also H=0, so the next inner cut is again (0,0). Induct over actual full pairs. If every pair is equal, the output is palindromic (the true odd center is self-reflected). Otherwise the first unequal pair has larger high digit. Thus every flat image with nonzero units satisfies y≥rev(y). The argument uses true physical carries and works through the even/odd center, not a padded approximation.

## Universal same-next rootless repick for nonpal growth sources

Let n>0 be an actual nonpalindromic G source, width M; in particular A(n) has width M+1. Its outer raw sum q0 (leading + units) lies in 9..18: the high incoming carry is at most one. Define n*:

* If 9≤q0≤17, replace just the two endpoint digits by high a=max(2,q0−9) and low b=q0−a. Then 2≤a<b≤9 (for q0≤11, a=2; otherwise b=9). All interior digits stay unchanged.
* If q0=18, both endpoints are 9. Since n is nonpalindromic, some ordinary mirrored pair is unequal. At the first such pair from the exterior, put its smaller digit on the high side and larger on the low side (leave it unchanged if already oriented). All other digits stay unchanged.

The repick preserves width, leading nonzero, and every true symmetric raw coefficient including an optional odd center. Consequently A(n*)=A(n) by positional addition. It remains the same genuine G, and ALL later actual values are identical, without any clock bound. The repick is nonpalindromic because in the first unequal pair its high digit is smaller; it has leading≥2 and units nonzero, so n*<rev(n*) and the literal orientation lemma makes n* rootless.

This map modifies at most two digits in one reflected pair. Its fiber size is at most 10: for q0≤17 the unchanged interior and raw outer q fix all but one of at most ten endpoint splits; for q0=18 the first unequal index is unchanged by repick, all other digits are fixed, and only that pair's two orientations are possible. No overlap between q0 cases can occur in a fiber because q0 is preserved.

## Arbitrary chronological histories

For arbitrary depth k (including depth chosen by a future stopping condition), consider a finite family H of literal histories beginning at width M at an actual nonpal G source n, with all subsequent rows safe up to the chosen finite end. Assume that replacing n by its above same-next repick keeps the annotated history in H. In particular this holds for full initial digit-split support, even when H conditions on any property of the entire *subsequent* trajectory: exact endpoint state and width, further growth chronology, first-hit delay, or survival through k actual growth epochs. Initial labels that distinguish literal digit splits, and the requirement of earlier literal reachability, are not covered. Each repicked history has no earlier predecessor at all, although its later endpoint may have alternative earlier ancestry.

Let w≥0 be a finite measure with total mass >0 and assume w(h)≤C w(h*) for a finite C≥1 uniform in M and k. Grouping by image, each rootless-repicked history receives at most 10 sources, giving

    mass(H) ≤ 10 C mass(rootless histories in H).
    
Therefore every such conditional history measure has rootless fraction at least 1/(10C), independent of the number of surviving growth epochs already in the history. A strictly positive bounded-range local product on the **initial** literal digits satisfies this hypothesis uniformly because just two digits change; uniformly bounded local split weights and unchanged future-history weights also suffice. No future carry pattern, all-time survival, or history independence is assumed.

A particularly simple exact variant: restrict to q0≥11, so both endpoints of every source are at least 2. Reversal acts on literal histories by replacing only their initial source n with rev(n), which has the same true width and exact same successor. No fixed point among nonpal sources. Exactly the smaller orientation has leading≥2 and is therefore rootless. Under reversal-invariant support and weights, the two-member orbits show rootless mass ≥one half (the other orientation may also be rootless). This variant preserves n mod9 and 11|n because digit reversal preserves mod9 and changes mod11 by a parity-dependent sign. It requires no bounded-local-distortion assumption.

For the bounded-edit selector, q parity sum constraints automatically preserve mod9 and, at odd width, mod11, since the reflected positions have the same parity. At even width an arbitrary one-pair split can change the residue mod11: no residue-filtered mass claim in that case unless the chosen support is itself closed under the repick. In particular don't apply the 1/(10C) bound to reached divisible11 source cohorts without checking this.

## Exact limitation

The preceding mass obstruction differs from the universal growth-reset internal-blocker result: it holds for **arbitrarily long safe tails**, since the entire actual tail is unchanged. However it is only a literal chronological-history obstruction. It does not show rootlessness of the endpoint state or even of its full samefold class, and it does not exclude earlier extension through a different source representative that merges after one clock. A pushforward to distinct endpoint states may erase all orientation information. Thus rejecting rootless literal reps, or weighting only genuinely reachable endpoints, escapes the obstruction; no positive limiting survival bound on those supports is presently proved.

## Formal source and exact check

`ChronologicalRootlessRepick.lean` is a standalone local arithmetic source draft: paired F carry orientation and path induction, actual outer G bound, endpoint selection, saturation, single-pair orientation, and equal-weight grouped-pair mass. Strict Lean 4.19 and official checker are pending unless separately replayed. The original full-word and arbitrary-history adapters above are paper arguments. An independent exact finite arithmetic check of the local carry equation and all outer/unequal digit selectors is included; it is not a finite-horizon orbit test.
