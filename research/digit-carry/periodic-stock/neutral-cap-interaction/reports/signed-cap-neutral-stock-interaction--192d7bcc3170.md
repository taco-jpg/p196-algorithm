# Signed detached-cap interaction through an unbounded neutral stock

2026-12-31 Pacific. **Exact original-decimal arithmetic certificate and obstruction for a specified pair of families; not a Lychrel existence proof; no Lean kernel check.** This work is distinct from fixed-AB emission and arbitrary-clock cap search. The input caps are from research/checkpoints/isolated-pulse-detachment/{trace.json,ancestry-depth15.json}, blobs 646b84fc6c329a3222691d36cdbd05e8eb7fc516 and 6280490d18bd7c72afdf86ccd09329047ff89c32.

## Real seed families and actual clocks

Fold ordinary mirrored digit sums from the exterior to the center. Let

    H10 = [1,8,14,11,9,6,7,11,11,9]
    H9  = [1,8,11,9,13,16,13,7,5]
    U   = [10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10]
    V   = 18-U (pointwise).

Use even, actual finite input rows:

    A(n) = H10 ++ 6^6 ++ U ++ 9^(n+3) ++ V ++ 12^9
    B(n) = H9  ++ 6^6 ++ U ++ 9^(n+3) ++ V ++ 12^13

Widths 132+2n and 138+2n. Here 6^k means k copies of the folded coefficient 6, not exponentiation in an integer digit word. Realize q by high-side digits min(9,q_i) and reflected low-side digits max(0,q_i-9). The leading digit is 1, trailing digit 0, so the initial integer is nonpalindromic. The true center is absent. Every subsequent step uses the original finite decimal reverse-and-add, not an externally supplied F/G word.

## Signed contact law

For coefficient x and incoming carry a in {0,1}, define e=floor((x+a)/10) and d=x+a-10e. The map a->e is constant 0 for x<9, identity for x=9, and constant 1 for x>9. Exact complementation is

    (18-x)+(1-a) = 19-(x+a),
    e_comp = 1-e, d_comp = 9-d.

In a run of 9s the two directional carry inputs a,b are propagated unchanged from the cap on each side. On a no-growth clock the entire folded run is replaced by 18-9(a+b), independent of run length. On a growth clock the same value occurs on the common interior of the shifted fold. In particular opposite ports preserve 9, while equal ports switch it to 0 or 18. The transition is nonlocal across any finite number of neutral columns and the clock and center are still physical.

## Exact affine event

Normalize the full symmetric coefficient row by traversing its runs from the low end with carry zero, append the true final carry, and zipper the two reflected halves of the actual output digits. Run lengths are affine a*n+b. Each comparison is justified for all n>=N by exact integer inequalities; N is raised only when necessary. Odd center is recovered from the actual normalized digit at index floor(width/2). Palindrome is tested by actual digit zipper, not merely by a surrogate column predicate. See verify.py.

The first loss of the tracked neutral stock is:

| family | domain | actual elapsed steps | actual growth count | new center sum | resulting stock |
| --- | --- | ---: | ---: | --- | --- |
| A | n>=60 | 151 | 65 | 2 | 0^(n-53) |
| B | n>=47 | 147 | 58 | absent | 0^(n-45) |

At the decisive no-growth step, A has immediate folded neighbors 10 and 12 around its 9-stock; B has 11 and 10. Both directional carries equal 1, so the entire surviving neutral stock changes to 0 in one clock. The prior A center sum is 0; prior B center is absent. All input and output rows through each event are genuine nonpalindromes. No return to either entry family occurs through its respective first-switch event over the stated entire affine domain; compare the complete run skeleton and affine lengths, deriving the target parameter from width, not from a presumed clock.

Independent direct integer replays passed for A at n=60,61,80,1000 and B at n=47,48,67,1000. A separate exact folded-digit contact scout followed both actual families for n=1..128, 1200 clocks each: 307200 steps, 256 roots visited zero, no palindrome encountered, zero returns to either entry template. This finite scan is not an exclusion of later returns.

## Irreversible stock and required variable-time reset

A folded stock of x=0 or x=18 occupying [a,b] has an inherited interior [a+1,b-1+g] after one actual step, where g is actual width growth. In fact the normalizing carry in either mirrored run is reset after its first cell; both digits in that interior are x/2. Inductively after T clocks and G growths the inherited stock length is at least L-2T+G when positive. This holds regardless of what the caps and clock do and regardless of other newly born stocks.

Both A and B entry templates have no zero columns. Thus any actual return from the switch row to either A(n') or B(n') requires

    2T-G >= L,

where L=n-53 or n-45, respectively, and G is the growth AFTER the switch. In particular T>=ceil(L/2), so no uniformly bounded-duration post-switch reset can return these families for cofinally many n. For entry width constants S_A=132, S_B=138 and switch growth G0, exact width bookkeeping also gives

    G = S_target-S_source+2(n'-n)-G0,
    T >= n'-n+ceil((S_target-S_source+L-G0)/2).

This excludes trying to turn a still-persistent long zero stock back into the same neutral 9-stock by a bounded cap role exchange. It does NOT exclude an event-driven variable-duration extinction and regeneration, a new stock elsewhere, or different signed caps. The constructive target is a genuinely linear-time depletion macro with a reusable endpoint and stock birth, not another fixed AB emitter. A repeated exact affine state with a nonnegative parameter shift, or two such templates returning after variable-duration verified safe intervals, would suffice for a finite seed. Neither was found here.

Serotine registration rejected with AGENT_LIMIT. No local Lean executable was available; exact affine computation and direct decimal integer checks are not Lean verification. No change to original definitions or theorem status.
