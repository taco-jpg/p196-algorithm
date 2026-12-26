# Two-nine affine upper incoming selectors

## Exact scope and status

The source/audit pair is d0ab239a483f29ca76cd87fa773f0ed1af9ad1e9. The two standalone public theorems require a positive actual time, W>=5, a canonical orbit-196 row, and a natural bit a<=1. Their target prefixes are [2,9+5a,13] and [2,9+5a,14-a]. Each conclusion preserves the SAME canonical predecessor at k-1, its actual width, admissibility, next-width equality, the complete emitted-column equality for every i<W, and all stated actual low/reflected carries.

This is source-only work. Genuine independent source review and native verification remain pending. Neither target's occurrence nor a global exclusion is asserted. The upstream Root7/8 source is not imported or assumed.

## Complete surviving alternatives

Use z=0 for the third target13 and z=1 for the third target14-a. The private unified third target is 13+z(1-a).

| Input bit | Incoming clock | Exact parent prefix | Low cuts 0,1,2,3 | Reflected cuts L,L-1,L-2,L-3 |
|---|---|---|---|---|
| a=1 | Nongrowing, L=W | [1,7,6] | [0,0,0,0] | [0,0,0,1] |
| a=0 | Growing, L+1=W | [11,7+9b,6+z+9c] | [0,1,b,c] | [1,b,c,h] |

The nongrowing case derives L=W>=7. The growing b,c,h remain actual carry bits, each <=1. They are not free residue choices detached from quotient guards.

| Growing parent width | Required compatibility |
|---|---|
| L=4 | z=1, b=c, h=1 |
| L=5 | c=z, h=b |
| L=6 | h=c |

Thus the tail13 theorem derives W>=6 and its growing parent has L>=5. The tail14-a theorem retains the possible W=5 growing corner, with a=0, L=4, b=c, h=1. No input-width premise is silently strengthened.

## Nongrowing derivation

The accepted NgCell relation retains BOTH original carry quotients and the emitted column equation. Output outer2 gives parent outer1, low1=0, reflected1=0. Output second9+5a then gives parent second4+3a, low2=0, reflected2=1-a.

For a=0 the third cell has low/reflected inputs0/1. Output13+z forces parent third16+z, low3=1, reflected3=1-z. On this SAME actual canonical parent [1,4,16+z], the accepted public Actual196OuterOneGlobal.actual196_outer_one_tail theorem gives third<=second+9=13 because second is positive. This contradicts third>=16. Its actual call uses t,r,L,hr,hp0, where t=k-1 and hr is the original selected canonical witness. No new existential witness or extra time premise is introduced.

Therefore a=1. Both inputs then have third13. With low/reflected inputs0/0, the third cell forces parent third6, low3=0, reflected3=1. Together with the previous cells this gives exactly [1,7,6], low0000 and high0001.

Since this parent is nongrowing, L=W>=5. At L=5, reflected cut L-3 is low2, contradicting1=0. At L=6 it is low3, again contradicting1=0. This proves L>=7. The proof rewrites explicit index equalities and keeps L=W as a named equality; it does not delete the outer width binder through ambiguous substitution.

## Growing derivation

Growing outer2 gives parent outer11 and low1=1. The second emitted residue and reflected quotient jointly force a=0 and parent second7+9b. Here b is the actual reflected carry1; the affine forward quotient proves actual low2=b.

The next cell retains c=(x+h)/10 together with
(x+b)%10 + (7+9b+c)%10 = 13+z.
It forces x=6+z+9c. The actual low3 is c by its forward quotient. The final reflected cut h remains explicit.

At L=4, reflected columns1/2 give 7+9b=6+z+9c. Bit bounds yield z=1 and b=c. Reflected cut L-3 equals low1, so h=1.

At L=5, central column2 is twice the central digit. The parity equation 2*d2=6+z+9c with z,c bits gives c=z. Reflected cut L-3 equals low2, so h=b.

At L=6, low3 and reflected3 coincide, yielding h=c. The separate b bit is preserved.

## Exact prior work reused

Eleven full private declarations are copied byte-for-byte from the actually accepted NineFourteenTenTwo source3990: the cell relations, growing emission and quotient adapters, same-canonical column equality, actual predecessor existence, ng_0_0_2, growing_head_small, and affine_low_carry. The original successful module's source and three receipt pins are tied through its already completed 739-check intake. The historical cohort's failed and unattempted remainder remains explicit. No old object or proof was read or rerun.

Only Foundation and accepted Actual196OuterOneGlobal are imported. The latter's exact public type, original source and saved intake are bound in REUSE_AND_DEPENDENCY_BINDINGS.json. Its mathematical proof is not reconstructed.

The older Basic.two_nine_excluded theorem was inspected and not reused. It concerns Compatible labels under two no-overflow Local histories with small final outputs; it is not an unconditional actual canonical [2,9] exclusion.

## Verification boundary

The five new scalar implications were checked once over 836 bounded assignments:25 satisfying antecedents and0 counterexamples. Exact code/results are preserved. This is a new-only sanity diagnostic, not native acceptance or an old census rerun.

The author text/hash/API checker has108 passing checks. It verifies all11 donor declarations, both complete raw public/audit types and eleven-argument applications, accepted supplier bindings, explicit carry/width fields, and the absence of new ambiguous substitution or broad fallback tactics. Fourteen manual mathematical findings are separate. Initial author-checker assumptions about historical stage receipt layout/status were corrected transparently; source/audit bytes did not change.

No original endpoint, binary, production intake, native process or ref mutation was used. The fixed native cohort is unchanged. The global196 problem remains undecided.
