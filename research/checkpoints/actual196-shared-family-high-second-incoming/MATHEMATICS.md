# Actual shared-family high-second incoming reduction

**Status: SOURCE_ONLY_UNCOMPILED.** The author checker is a source/API/scalar check. It does not establish Lean acceptance. P196 remains unresolved.

## Exact actual claim

Assume Canonical(orbit196(k),d,W), W>=5, h,b,c<=1, b<=c, 和 the exterior
E=[10,14,5+h+9*b,9+9*c].
The existing actual high-second selector gives h0=>c=b 和 h1=>b=0. Hence h+b<=1 和 s+c<=1 for s=1-h-b.

The new endpoint `actual196_shared_family_high_second_incoming` selects the SAME actual predecessor f at k-1. It retains Canonical, Admissible, nextWidth, the all-column map, strict clock, 和 every displayed carry:
- width W, final carry0;
- prefix [5,7,2+h+5*b,4+5*c+5*s+5*j];
- low [0,0,0,0,j], high [0,0,0,s,1-c];
- j<=1 和 j<=s, with j the selected predecessor's carry4.

The source's existential f is the canonical immediate predecessor, not a projected local row.

## Paired-cell derivation

If the incoming step grows, output head10 forces source head9, first low carry0 和 first reflected carry1. Its second output is then source_second mod10, at most9, contradicting14.

Nongrowth gives source first5 和 second7, with both next low/reflected carries0. The third paired cell gives source2+h+5*b, low carry0 和 reflected carry s. For the fourth cell, retain j as its outgoing low carry. The exact equations give source4+5*c+5*s+5*j, reflected carry1-c 和 j<=s.

The complete parameter forms are:

| h | b | c | j | predecessor prefix | low | high |
|---|---|---|---|---|---|---|
| 0 | 0 | 0 | 0 | [5,7,2,9] | [0,0,0,0,0] | [0,0,0,1,1] |
| 0 | 0 | 0 | 1 | [5,7,2,14] | [0,0,0,0,1] | [0,0,0,1,1] |
| 0 | 1 | 1 | 0 | [5,7,7,9] | [0,0,0,0,0] | [0,0,0,0,0] |
| 1 | 0 | 0 | 0 | [5,7,3,4] | [0,0,0,0,0] | [0,0,0,0,1] |
| 1 | 0 | 1 | 0 | [5,7,3,9] | [0,0,0,0,0] | [0,0,0,0,0] |

These are necessary forms of the selected actual row. No form's occurrence is asserted.

## Prepublication boundary correction

The first draft incorrectly forced fourth14 in the h0/b0/c0 case. The exact scalar cell also permits x=9, low4=0, reflected4=1. The private Lean statement `shared_high_fourth_boundary` explicitly proves both NgCell9/0/1/9/0/1 和 NgCell14/0/1/9/1/1 by a closed decision proof. The erroneous stronger source was never committed. RESEARCH_CORRECTIONS.json preserves its exact rejected scalar body 和 the correction.

The earlier concrete physical witness at d0880b3134b24a88d4f2f8bcb90f400ccab4af57 separately demonstrates that the new [5,7,3,4] predecessor can itself come from growth. This packet does not force its next older branch.

## Complete B attachment

The full endpoint `actual196_two_fourteen_fourteen_shared_high_second_frontier` imports the complete selected B parent. It keeps every old variable, guard, Canonical row, width, strict clock, all-column join, carry, selector 和 growing alternative.

Only two conclusion frames are inserted:
- Under the retained uZ=1 guard, the SAME jZ@(k-11), width W-4, gains mZ@(k-12) of that same width.
- Under the retained uH=1 guard, the SAME jH@(k-11), width L-2, gains mH@(k-12) of that same width. The existing join L=W-2 remains.

Both source calls use the already selected jZ/jH. The literal subtraction identity (k-11)-1=k-12 transports the clocks. Each insertion is984 bytes; the whole17682-byte parent is recovered from the new19650-byte type by inverse frames. The complete imported audit repeats both raw types1090/19650 with16/9 explicit callers.

## Remaining mathematical obstruction

A uniform earlier-return theorem still needs a transition from every retained earlier profile into a closed finite family, preserving the actual row history. This packet exposes five forms under the existing high-second guards; it supplies no full branch closure, no independent realization assumption, 和 no P196 conclusion. The other uZ/uH guards remain unchanged.
