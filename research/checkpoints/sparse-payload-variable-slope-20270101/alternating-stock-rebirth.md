# Rank-retaining alternating packets give unbounded central-zero stock rebirth
2027-01-01. Paper derivation and executed Python 3 exact-integer regression only; NOT Lean kernel-verified, NOT a decimal Lychrel existence proof. Original Lychrel196.step unchanged.

## Construction: rank e to stock 5(e-1)
Let e=4r+1 >=5, w=5e, k=(w-5)/4, with indices from LSD. Define symmetric raw pair-sum tape q of length w as follows, using columns j mod e, j=0,...,e-1.
* j=0 or e-1: outer endpoint q_0=q_(w-1)=18, the two odd indices in the column have value9, all other indices0.
* other even j: both odd indices have value18, all others0.
* odd j: q_j=q_(j+4e)=9, q_(j+2e)=18, others0.
Reflection w-1-i sends j to e-1-j and h to 4-h in i=j+he. Thus q is symmetric. Every folded column sum is36. The entire tape is (18,9,(0,x_1),...,(0,x_k),0,(x_k,0),...,(x_1,0),9,18) with x_i in {9,18}; center even index because e=1 mod4. (The formula is for the half followed by center and reflected half.)

Construct digits d_i with d_i+d_(w-1-i)=q_i and column sum18. For each distinct mirrored residue pair, lo_j=sum max(0,q_i-9), hi_j=sum min(9,q_i), lo+hi=36, hence 18 lies in the feasible interval. Assign one column then its reflection. For a fixed mirror residue, the actual center digit is0 and all other pairs contribute half the column total, hence18. In residue1 the three nonzero raw entries are9,18,9. Force d_1=0, the other 9 entry to9, and d_(1+2e)=9; then the reflected digit d_(w-2)=9, so N is nonpalindromic. Both outer digits are9. This gives a genuine positive seed N with true width w and maximal centered zero stock exactly1 (adjacent raw pair nonzero). Both N and its actual reversal are multiples of Q=10^e-1 since their folded digit sums are18. No change of alias is used after N.

## Exact two-clock rebirth and another safe clock
A=step(N)=sum q_i 10^i. Normalizing q in ordinary decimal gives outer LSD digits 8,0,1 and MSD digits 1,8,9. Each interior x_i is normalized as 9 or8 with outgoing carry b_i=0 or1; the next zero normalizes to b_i and resets the carry. The alternating interior and the reflection, shifted by the additional leading1, therefore give raw(A) exactly
    (9,8,10,9^(w-5),10,8,9).
Indeed every interior reflected sum consists of x_i mod10 plus its outgoing carry, which is 9 for either x_i=9 or18. The first three and last three raw entries follow from the stated outer digits. Its center pair sum is9, so A has zero stock0 and is nonpalindromic (an odd pair sum cannot be split equally). A has width w+1 and retains Q.
Normalizing raw(A) (with carry1 from the first 10 across all intervening 9s) gives
    B=step(A)=991*10^(s+3)+89, s=w-5=5(e-1).
The maximal centered zero stock of B is exactly s (top cap991, padded low cap089). It is nonpalindromic: second outer digits9 and8 differ. Width w+1. It has digit sum36, so no repunit rank >=5 can divide B. To justify the latter, a positive multiple of 10^h-1 has each folded cyclic carry >=1: every cyclic rotation of its nonzero folded column word is a positive multiple of 10^h-1, and the quotients are exactly the cyclic carries. Summing the carry equations gives digit sum >=9h. Thus B loses the rank e factor, for every allowed e, and does not enter another high-rank factor immediately.
One more actual clock is
    C=step(B)=1971*10^(s+3)+288,
of width w+2 and stock s-1. This follows from 991+reverse_3(089)=1971 and 89+reverse_3(991)=288; the true endpoints 1 and8 certify safety.
Hence a genuine safe macro GFG realizes stock 1 -> 0 -> 5(e-1) -> 5(e-1)-1 and retained rank e -> e -> factor loss, uniformly for all e=1 mod4, e>=5. It escapes the prior monotone positive-stock obstruction by passing through stock0. It is not a fixed-offset rank scan. The digit-split construction is an exact folded-column/cyclic-carry witness with constant c_j=2, satisfying all true-width and center restrictions. This is a finite bridge, not a recurrent family.

## Obstruction and remaining closure
All choices of the interior alternating 9/18 packets that satisfy the folded condition coalesce to B: the regenerated stock is paid for by a long pre-existing alternating reservoir; digit mass is reduced to36. To renew at arbitrary rank after B, mass must be replenished in actual intervening clocks. Since digitSum(step(n))<=2 digitSum(n), reaching another rank f requires at least ceil(log2(f/4)) clocks after B (when f>4), in addition to the physical center/width conditions. This is only a necessary condition; no global closure or finite Lychrel witness. The next constructive target is a genuine noncoalescent bridge from the cap evolution at B across contact back into an alternating reservoir of higher rank, with a proof of safety throughout, or an invariant excluding that return. No finite cap experiment is treated as all-time safety.

## Executed evidence
Python 3 exact integer regression: 200 distinct ranks 5,9,...,801; checked true widths, maximal stocks, folded digit sums, actual n+reverse(n) for all three clocks, nonpalindromes and the factor retention/loss. No assertion failed. Rank5 example: 9909000900090909090900009 -> 18909091809181809180909108 -> 99100000000000000000000089 -> 197100000000000000000000288.
Original README and probe recovered at the two requested commits. Current issue506 research frontier remains open. Lean/lake not installed in local runtime; no formal theorem claim. Serotine registration rejected with AGENT_LIMIT; not posted there.
