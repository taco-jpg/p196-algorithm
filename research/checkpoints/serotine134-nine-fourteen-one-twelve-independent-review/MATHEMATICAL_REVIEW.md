# Whole adjacent-port source/API review

Current source: cc963831941011a281140fce350e05352fd4c08a. Original audit: 7b0d371e070cbe88b1c4a05195a33489154e3266. The earlier ccea print-only layer remains historical; the current source additionally repairs three decidable nongrowth wrappers.

## Retained rows 和 carries

| Target | Same predecessor | Low carries | High carries | Width |
|---|---|---|---|---|
| [9,14,1,12] | [4,17,0,6] | [0,0,1,0,0] | [0,1,0,0,0] | W |
| [4,17,0,6] | [2,8,10,2] | [0,0,0,1,0] | [0,0,1,0,1] | W |
| [2,8,10,2] | [1,4,5,1] | [0,0,0,0,0] | [0,0,0,0,0] | W |
| [1,4,5,1] | [10,3+9b,11,9] | [0,1,b,1,1] | [1,b,1,0,0] | L=W-1 |

The witnesses are respectively p,q,r,s at clocks k-1,k-2,k-3,k-4. The theorem keeps all canonical representations, admissibility conditions 和 full column joins. The bound b<=1 retains both terminal choices.

## F01 — Immutable current candidate

All 42 declarations in the corrected 40,038-byte source were inspected with the complete original 5,223-byte audit. The current source authority is cc963; the original audit authority remains 7b0. The three source-print requests remain literal through the compatibility successor.

## F02 — Foundation-only dependency scope

The sole Lean import is the accepted Foundation. Its ordinary source identity 和 Admissible interface were already authenticated in the immediate donor review. Positive outer column is ha.2.1; boundedness, reflection 和 central parity retain their original projections. No unaccepted donor module is imported.

## F03 — Literal donor custody 和 reviewer role

All 27 complete helper bodies equal the actual 1f3 donor. The declared helper hashes include one trailing newline. Three utilities descend from the reviewer's earlier Task52 authorship; they receive no new independent mathematical credit. The earlier whole donor review remains separately attributed.

## F04 — New nongrowing fourth cell

NgCell x 1 0 6 a b implies x=2, a=0, b=1. The universal proof splits the two formal bounded carry parameters before solving the quotient/emission equations. It does not substitute a let-bound carry index.

## F05 — Growing fourth1 after affine third

With c,d,e bounded bits, d=(x+e)/10 和 (x+c)%10+(2+9c+d)%10=1 force c=1,d=0,x=9,e=0. For c=0 the delayed residue is at least2; for c=1,d=1 it is2. The remaining delayed residue is1, so the other residue is0; the quotient0 then fixes x=9,e=0.

## F06 — Growing fourth2 exclusion

For b,c bounded bits, the delayed residue (4+9b+c)%10 lies in {4,5,3,4}. Adding a nonnegative residue cannot produce2. The source splits the two bits explicitly; no bound on x beyond natural-number nonnegativity is needed.

## F07 — Terminal growing predecessor profile

Outer1 yields predecessor outer10 和 low carry1. The literal second/third inverses give p1=3+9b 和 p2=2+9c on the same p,L. The new fourth1 scalar forces c=1,d=e=0,p3=9. The retained row is [10,3+9b,11,9], low [0,1,b,1,1], high [1,b,1,0,0], with b still bounded but free.

## F08 — Source widths4 through6

Reflection at widths4,5,6 would respectively identify p0=p3, p1=p3, p2=p3. These require 10=9, 3+9b=9, or 11=9. Each contradicts the retained exact row; no disjointness of low/high carry indices is assumed.

## F09 — Source width7

At width7 the middle column is p3=9. The Admissible central-parity condition requires this column to be even, giving a contradiction. The exact middle-index obligation is supplied at index3.

## F10 — Source width8

At width8 the high index L-4 is the same index4 as the low carry. The retained profile gives that identical carry both0 和1. This excludes width8 without replacing either carry by an independent bit.

## F11 — First nongrowing edge

[9,14,1,12] gives the same predecessor [4,17,0,6], low [0,0,1,0,0], high [0,1,0,0,0]. Each cell consumes the previous low/high pair; the last target12 cell has inputs0,0 和 yields p3=6 with both next carries0.

## F12 — Second nongrowing edge

[4,17,0,6] gives [2,8,10,2], low [0,0,0,1,0], high [0,0,1,0,1]. The exact new NgCell x 1 0 6 is used for the fourth column; its high carry1 is retained.

## F13 — Third nongrowing edge

[2,8,10,2] gives [1,4,5,1] with all five low 和 high carry entries0. Each of the four zero/zero cells is applied to the exact target value 和 same source width.

## F14 — Growing alternatives before the three NG links

The first growing alternative is excluded by the exact [9,14] third1 donor argument; the second by the exact [4,17] second-column cap. The third growing alternative would have source [11,6+9b,4+9c,...], then fourth2 contradicts the new delayed-residue bound. No growth alternative is silently dropped.

## F15 — Actual terminal lift 和 positivity

For actual [1,4,5,1], the positive clock comes from the accepted clock/width bound. A nongrowing predecessor would have outer0 by the target outer1 cell, contradicting Admissible positivity. The remaining carry is1, so nextWidth gives L+1=W. The exact growing profile yields L>=9 和 W>=10.

## F16 — Four SAME canonical witnesses

The composite first obtains p at k-1, then q from that p at k-2, then r from q at k-3, then s from r at k-4. All four Canonical facts, all four Admissible facts, all four full column joins 和 all eight carry vectors are retained. The first three widths remain W; only the final source has width L with L+1=W.

## F17 — Clock lower bound 和 width projection

Nat.sub_sub normalizes the nested predecessor clocks without introducing new witnesses. The terminal positive clock k-3>0 supplies k>=4. The terminal width W>=10 passes unchanged to the composite 和 the separate width-lower theorem via its exact second conjunction projection.

## F18 — Resolved Std compatibility finding

The three previously unsupported by_contra wrappers are replaced by decidable equality cases. In the zero branch the desired carry equality is returned; in the nonzero branch carry boundedness gives1 和 the unchanged growing exclusion supplies False.elim. Exactly three 69-byte increases preserve every declaration header, every public proof, the audit 和 diagnostic suffix.

## F19 — Full API 和 diagnostics

The three raw public/audit types match byte for byte at 1023/2918/222 bytes; trimmed maps are1017/2912/216 bytes. All three audit examples supply the same nine explicit arguments in order. Source 和 audit contain exactly the same three fully qualified #print axioms requests.

## F20 — Precise unresolved frontier

The result is an incoming cover, not an occurrence claim or a universal exclusion. Both b=0 terminal [10,3,11,9] 和 b=1 terminal [10,12,11,9] remain. Current Lean compilation, strict warning behavior 和 actual axiom observations remain pending; no scalar census or native invocation is credited.
