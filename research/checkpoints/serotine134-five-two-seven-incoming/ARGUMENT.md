# Five-two-seven incoming profile

Status: SOURCE_ONLY_NATIVE_PENDING. This packet has no native acceptance claim.

## Exact statement

For a SAME canonical row of orbit 196 at positive time k, of width W at least 5, with folded prefix [5,2,7,r] and r in {10,9,14}, the theorem returns its SAME canonical immediate predecessor at time k-1, also of width W. It retains the complete nextColumns equality for every index below W, not only the four displayed coefficients.

| Current fourth r | Immediate predecessor prefix | Low carries 0 through 4 | Reflected carries W through W-4 |
| --- | --- | --- | --- |
| 10 | [2,11,3,5] | [0,0,1,0,0] | [0,1,0,0,0] |
| 9 | [2,11,3,4] | [0,0,1,0,0] | [0,1,0,0,1] |
| 14 | [2,11,3,7] | [0,0,1,0,0] | [0,1,0,0,0] |

The shared symbolic endpoint preserves r, z, and the final reflected bit h in one disjunction. In particular, it does not independently mix the fourth coefficient and its carry.

## Nongrowing clock

The accepted-owner-reported public theorem ZeroGapFiveTwoIncomingGrowth.growing_five_two_impossible is applied directly to the actual predecessor and the exact output heads 5 and 2. Admissibility bounds the terminal carry by 1, so failure of the growing case forces terminal carry 0. No proof of that existing clock exclusion is reconstructed here.

## Four scalar cells

The reused NgCell representation is:

x <= 18, a <= 1, b <= 1;
a = floor((x + lo)/10);
hi = floor((x + b)/10);
y + 10*(a + hi) = 2*x + lo + b.

It binds a to the low outgoing carry and b to the SAME reflected incoming carry at the next cut.

1. (lo,hi,y)=(0,0,5): hi=0 bounds x+b below 10, hence a=0. The remaining equality 5=2*x+b, with b a bit, forces x=2 and b=1.
2. (lo,hi,y)=(0,1,2): if x<10, the high quotient forces x=9,b=1, contradicting the emission equation. Thus a=1, and 22=2*x+b forces x=11,b=0.
3. (lo,hi,y)=(1,0,7): high quotient 0 bounds x+b below 10. The only possible a=1 case is x=9,b=0, which contradicts the emission equation. Therefore a=0 and 6=2*x+b force x=3,b=0.
4. (lo,hi,y)=(0,0,r): a=0 and r=2*x+b. The three retained values give (r,x,b)=(10,5,0), (9,4,1), or (14,7,0).

These are symbolic consequences of the actual cell equations. No arbitrary-seed census, repeated graph search, or finite-sample replacement is used.

## Canonical attachment and widths

The four reused helper declarations come from the independently reviewed first-edge source 0bc95f9b. They use Foundation canonical_exists, representation_next, decimalLength_of_canonical, and value_injective to obtain the actual predecessor. The output width is the given canonical width W. Since nextWidth is at most predecessor width plus 1, W>=5 provides a predecessor width at least 4 for all four scalar cells. The nongrowing conclusion then identifies that predecessor width with W exactly.

## Application to the retained source35 witness

The existing Manager82 source35 is SOURCE_REVIEWED_UNCOMPILED and is not imported here. Its retained a at t-17 of width W-1 has the original surviving prefix [10,4,6+9*v,9*w]. The first-edge theorem 0bc95f9b gives the selected nongrowing row at t-18, of that same width, with one of [5,2,7,10], [5,2,7,9], [5,2,7,14]. This new theorem then supplies the next actual row at t-19, still of width W-1. The already-retained 110<=t and width bound provide positive time and width>=5. This paragraph identifies the exact application; no combined Manager82 proof or new occurrence claim is asserted.

The caller can retain all earlier full-column joins and carry facts together with the returned canonical predecessor. No original alternatives are removed by this cover.

## Scope and limitations

This is a necessary incoming cover. It proves neither realization nor exclusion of the three current rows. It does not cover Root's returned fourth values 11/16, Incoming's [5,2,3,0] branch, the owned [2,11,3,10] route, or the generic two-eleven clock theorem. The current pair has not been compiled, replayed, or audited natively.
