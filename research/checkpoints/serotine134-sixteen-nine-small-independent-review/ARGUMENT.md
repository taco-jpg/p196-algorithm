# SixteenNineSmallFivePredecessorProfile — source/API review

Current paired source/audit: `cc1e9b267fa4e0973108ddc0dd680830ce1bf8d9`.

The exact full1 source/API review passes, with native acceptance pending. The caller is the SAME original196 canonical row, k ≥ 5, W ≥ 4, u ≤ 7, and prefix [16,9,u]. It derives W ≥ 7 and retains five actual predecessor witnesses. No new caller guard, occurrence claim, or blanket image exclusion is introduced.

## Reviewer participation

A direct symbolic check of the proposed five-edge u≤7 chain, including the x=9 corner, delayed-emission exclusions and final width argument, was supplied before this review. The author states that this message arrived after the source/documentary packet was sealed. The current immutable source, proof terms, full API, actual witness/carry joins, donor bytes and imported audit are inspected independently of the source author. This is not an untouched independent discovery of the mathematical chain.

## Retained history

| Actual time | Width | Prefix | Forward clock | Low cuts | Reflected cuts |
|---|---|---|---|---|---|
| k−1 | W | [8,4,10+u/2] | NG | [0,0,0,1] | [0,0,1,u%2] |
| k−2 | W | [4,2,5+u/4] | NG | [0,0,0,0] | [0,0,0,(u/2)%2] |
| k−3 | W | [2,1,2+u/4] | NG | [0,0,0,0] | [0,0,0,1−u/4] |
| k−4 | W | [1,0,11] | NG | [0,0,0,1] | [0,0,1,u/4] |
| k−5 | W−1 | [10,9,1] | G | [0,1,1,0] | [1,0,0,h] |

All displayed divisions are natural-number divisions. The final h is the actual reflected carry on the final witness. Each row retains all eight fields: canonical identity, admissibility, clock, next width, the complete column join, prefix, low cuts and reflected cuts.

## F01 — Actual immutable pair and complete API

The current source and imported audit are both from cc1e9b267fa4e0973108ddc0dd680830ce1bf8d9. The sole public theorem has eleven explicit callers in the audited order. Its 3408-byte raw type and 3402-byte trimmed type match the complete literal audit and all four author API maps.

## F02 — Initial width guard

The caller assumes only W ≥ 4. If W=4, reflection equates column 1=9 with column 2=u, contradicting u≤7. The proof derives W≥5 before invoking the existing actual predecessor adapter; it does not add a hidden width hypothesis.

## F03 — Nongrowing zero/zero cell

The reflected quotient in NgCell x 0 0 y a b forces x+b<10. Therefore a=0 and y=2*x+b with b≤1, which gives x=y/2 and b=y%2. The new lemma preserves the full quotient and emission premises.

## F04 — Small-tail wrap corner

For NgCell x 0 1 u a b, x=9 is the a=0,b=1 corner and emits 9. The explicit u≤7 hypothesis excludes that corner. The remaining a=1 branch yields x=10+u/2 and b=u%2; no valid x=9 branch is silently discarded.

## F05 — First actual predecessor

Growth is impossible for output head16 by the copied corrected outer bound. The three actual cells give [8,4,10+u/2], low cuts [0,0,0,1] and reflected cuts [0,0,1,u%2] on the same predecessor.

## F06 — Second actual predecessor

A growing image with head8 has prior outer17. The retained reflected first carry is a bit, so its delayed contribution is at least7 and cannot produce output second4. The nongrowing cells yield [4,2,5+u/4], low cuts [0,0,0,0] and reflected cuts [0,0,0,(u/2)%2]. Natural division is retained literally.

## F07 — Third actual predecessor

A growing image with head4 has prior outer13 and delayed second at least3, excluding output second2. With t=u/4≤1, the nongrowing third cell for 5+t gives x=2+t, low3=0 and reflected3=1-t.

## F08 — Fourth actual predecessor

The growing alternative for output [2,1,2+t] has prior head11. The second emission and both quotient identities force prior second9, low2=1 and reflected2=0. The delayed third contribution is9, exceeding2+t≤3. The nongrowing cells instead give [1,0,11], low[0,0,0,1] and reflected[0,0,1,t].

## F09 — Final actual growing predecessor

The exact copied OuterOne nongrowing-image exclusion applies to output head1 using the actual admissible predecessor. Growth into [1,0,11] forces [10,9,1], low[0,1,1,0] and reflected first cuts[1,0,0]. The source makes no Global contradiction for the intermediate [1,0,11] row.

## F10 — Scalar proof shape and normalization

Eight new scalar proofs use explicit conjunction construction and ordinary omega. The delayed-second helper retains the reflected bit. The zero-remainder helper splits q=10/11 and h=0/1 before simplifying constant remainders and subtractions. These proof terms were inspected; no Lean execution or scalar census was performed.

## F11 — Five predecessor times

The public proof invokes actual_predecessor at k, k−1, k−2, k−3 and k−4. The stated k≥5 supplies every positive-time guard. Explicit time equalities transport the same canonical witnesses to k−2 through k−5; no witness is independently reselected.

## F12 — Width transports and equality selection

The first four actual clock conclusions are nongrowing and give L=N=P=Q=W. The fifth is growing and gives R+1=W. Each width substitution selects its named equality proof (hLW,hNW,hPW,hQW,hRW), avoiding an ambiguous variable-only substitution.

## F13 — Derived W≥7

The final actual predecessor has width R≥4. Width4 would reflect its second9 to third1. Width5 would make its third1 an odd central folded sum, contradicting actual admissibility. Hence R≥6 and W≥7.

## F14 — Forty retained history fields

Each of the five witnesses retains canonical identity, admissibility, actual forward clock, next width, the entire emitted-column join, the prefix, low cuts and reflected cuts. All forty fields were compared against an independently specified expected type and the actual final constructor order.

## F15 — Final reflected bit binding

The displayed h is instantiated with carry (columnSum z (W−1)) ((W−1)−3) on the final same witness. Its bound comes from carry_bounded; it is not an independently chosen bit.

## F16 — Donor and dependency boundary

Twelve complete private declarations match their actual immutable donor files: eight from ThreeFour, one from ElevenOne, one from the corrected G14 source and two from OuterOne. Foundation is the sole direct import. This review claims no new proof credit or replay for those copied declarations.

## F17 — Documentary correction

The original reuse metadata described thirteen copied declarations. The actual count is twelve total, including eight ThreeFour donors. The author corrected only that description and its manifest identity at 440b8b62c3b149803041853d68ed36b2709b6cc1. Complete raw forward/inverse frames and the exact three-path Git delta were checked; source and audit stayed fixed.

## F18 — Prior assistance and acceptance limits

R134 supplied a symbolic check of the proposed chain, including the wrap corner and width argument, before this review. R126 reports that the assistance arrived after the source packet was sealed. R134 did not author this source or its audit. The current source/API and proof-term review is genuine, but not an untouched independent discovery of the mathematical chain. Native acceptance remains pending.

## Reproduction and limits

The accompanying static verifier checks actual immutable text hashes, literal donor bytes, all forty expected fields, all eleven callers, full audit equality, exact source assembly and the documentary correction. Its 206 current checks pass. The author’s nine static checks are attributed separately. The verifier does not run Lean, enumerate scalar assignments, access an original endpoint, read binary payloads, invoke an intake or mutate a ref. Accepted donor proofs are reused as exact source bodies; no old proof was executed.
