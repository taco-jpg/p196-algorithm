# Nine-block global obstruction and exact higher-mass rank increase

Continuation of README.md. Ordinary reverse-add only. Paper proofs; HigherMassBridge.lean.txt is an UNCOMPILED base-block arithmetic draft. P196 remains unresolved. No workflow or paid usage was started.

## 1. Stronger uniformity from the unrestricted pair chain

For a destination of any odd balanced rank p, section 2 of README.md gives the rotated carry pairs (u_j,u_{p-j}), each weighted value divisible by 11. Consequently u_j=u_{p-j} mod 11. If every residue carry count is <=10, the two members of every pair must be EQUAL. The exact pair recurrence then gives 11u_j=11u_{j+1}, so the whole carry profile is constant. This improves the earlier small-difference bound from 9 to 10.

## 2. No all-time safe odd-balanced corridor of at most NINE padded rank blocks

Suppose every ordinary orbit state has an odd positive balanced rank p and odd positive mass m, actual width <=9p, and is nonpalindromic. Then m<=9; m=9 would require all 9p actual digits equal 9, itself a palindrome. Thus m in {1,3,5,7}. At each step the destination rank p' has U_i<=9 from its actual width, giving constant c. As before M=p*m and M'=p'*m' are odd positive, C=p'c odd positive, c<=9, and

    2M=p'(m'+c),  d=(m'+c)/2 odd,  M=p'd.

Here d in {1,3,5,7} because m'<=7 and c<=9, and d=1 forces m'=1. The effective mass update replaces one factor d of M by m'. Apart from 1 these are single primes 3,5,7. Write M0=K*3^a*5^b*7^e with K coprime to 105. By unique prime factorization each update preserves K and does not increase a+b+e. Thus M_t<=K*7^(a+b+e) for every t. The rank p_t<=M_t, so actual width <=9K*7^(a+b+e), contradicting strict increase of the ordinary positive integers in an infinite orbit.

This extends the global obstruction from four to nine blocks. Unlike a cap census it permits arbitrary switches of odd rank, mass, block count, and all true growth clocks. It does NOT rule out ten blocks, higher masses, nonuniform arithmetic-divisible states, or unbalanced intermediate clocks.

## 3. The ten-block threshold is sharp for an actual mass-increasing edge

For every positive odd r define an actual 30r-digit source. In LITTLE-ENDIAN order of 30 consecutive length-r blocks, each block is a repdigit with value x_b in the following vector:

    x = [4,4,4,4,4,4,4,4,4,4,4,3,4,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5].

Equivalently start with 15 blocks of 4 then 15 blocks of 5, and replace block indices 11,13,14,25 by 3,5,5,4. The leading block is 5, trailing block is 4. For P=3r, the three block-index classes mod 3 have totals [45,45,45], so this is a balanced odd mass-5 state at odd rank P, with exactly 10 padded blocks. Its actual width 30r is even; it is nonpalindromic.

The original reversal reverses the order of the repdigit blocks (each is internally palindromic), hence the actual folded digit coefficients are constant within each block and are:

    q = [9,9,9,9,8,9,9,9,9,9,9,8,9,10,10,10,10,9,8,9,9,9,9,9,9,8,9,9,9,9].

The only +1 deviations from 9 are at indices 13,14,15,16; the -1 deviations are at 4,11,18,25. Both sets have the same multiset of residues modulo 5, and also modulo 3. This design is an exact multidigit rank reembedding, not a one-hot graph.

The ordinary carry is zero until the first digit of block 13, whose q=10 starts it. It stays one through blocks 13..17 (q=10,10,10,10,9) and is killed by the first digit of block 18 (q=8). In digit indices, nonzero carry-in positions are precisely

    13r+1,13r+2,...,18r.

Hence C=5r, final carry zero, actual output width exactly 30r, and every residue of the NEW rank p=5r sees exactly one carry. Since the raw class totals mod 5 are [54,54,54,54,54], for every digit residue i modulo 5r,

    Y_i = 54 + 1 - 10 = 45.

Thus n+reverse(n) is balanced mass 5 at rank 5r, with six padded blocks and even width. It too is nonpalindromic: the residue fixed by the digit reflection has six digits, so a palindrome would give even residue sum, not 45. Both actual endpoints are divisible by their own rank modulus.

In terms of effective mass, M=15r -> M'=25r, an exact gain factor 5/3, with real finite seeds for every positive odd r. It is genuine rank increase P=3r -> p=5r, not rank decrease or relabelling of the same digit sum. The original ordinary map is used, with no padded leading-zero convention beyond valid accounting.

For a literal arithmetic representation let A=(10^r-1)/9, B=10^r=9A+1. The source block values are A*x_b. In the output, blocks 13,14,15,16,17,18 have base-B values A-1,A,A,A,0,8A+1 respectively. Every other block is q_b*A. These exact values give the full carry-consistent successor, including the true center between blocks 14 and 15.

At r=1 the seed is 555545555555555554344444444444 and the actual successor is 999989999999011109899999989999. The family also passes direct ordinary integer replay for r=1,3,5,7,9,21. The theorem above is the parameter-uniform proof; the replay is supplemental only.

## 4. A second genuine gain, with mass creation at fixed rank

For every odd p>=3 use 10p digits, little-endian source digits 4 on the first 5p positions, 5 on the last 5p positions, except x_(5p-1)=5 and x_(6p-1)=4. The two changes cancel in the same residue modulo p, so source balanced mass is 5. Folded q is 9 everywhere except q_(5p-1)=q_(5p)=10, q_(4p)=q_(6p-1)=8. The only carries are at positions 5p through 6p-1 inclusive, one per rank residue. Therefore output is balanced mass 9, with actual width still 10p. Both endpoints are nonpalindromic (even width, odd mass). The exact output in most-significant order is

    9^(4p+1) 0^(p-2) 1 0 9^(p-2) 8 9^(4p).

This is genuine 5 -> 9 mass creation. It demonstrates why the nine-block prime-stock obstruction cannot be extended just by replacing 9 with 10: replacing a factor 5 by 9 creates a new prime factor. This is NOT a cycle.

## 5. Renewal status

Neither positive family has been made renewable. The rank-increasing family at the tested r values preserves its new balanced mass 5 through three following genuine growth clocks, then exits odd mass at the next clock; that observation is finite replay only. Likewise the fixed-rank mass-creation family in the tested p values eventually exits odd mass. We do not assert that every parameter has the same later behavior without proof. Width must grow sufficiently before another multiplicative rank increase; e.g. the exact 3r->5r bridge ends at six rank blocks and cannot immediately reapply a ten-block source template. A true recurrence requires nonuniform multidigit stock that maintains safe odd mass or justified unbalanced clocks while restoring the occupancy/prime-stock budget.

HigherMassBridge.lean.txt contains the explicit finite block data, rank-residue sums, and symbolic base-B carry-chain draft. No Lean compiler or official replay is available in this runtime; the full original decimal digit-list adapter and the prime-stock factorization formalization remain unverified obligations. No all-time seed or final theorem acceptance claimed.
