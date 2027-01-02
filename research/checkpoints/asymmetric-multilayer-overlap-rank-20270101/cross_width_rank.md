# Constructive cross-width coalescence at arbitrary proper-divisor rank gain (2027-01-02)

Status: all-parameter paper proof, executed exact integer checker, local Lean draft not compiled. NOT all-time renewal. Independent pivot from inverse_width.md: change the exterior geometry, not the interior stock of the old contact family.

## Signed coalescence carry

Let the long folded word q have length W=2h, and the short folded word r have length W-1. Both are symmetric (units first). Pad r by zero at index W-1. Seek signed carries c_i in {-1,0,1}, c_0=c_W=0, with
    r_i=q_i+c_i-10*c_(i+1).
Telescoping yields identical integer targets, independent of each ordinary normalization carry. This is a sufficient exact condition for coalescence, not a relaxed congruence. An inward state (q,a,b) at pair i stores q_i,c_i,c_(W-1-i); next state (p,u,v) gives r_i=q+a-10u=p+v-10b. Require q,p,r_i in [0,18]. At the odd short center r_(h-1) must be even and equal q+a-10b. At the top q_0=1,b_0=-1,c_W=0 gives padded r_(W-1)=0. Every accepted symmetric word is realized by genuine digit splits, with positive high exterior digit. This imposes the true terminals, not padded source reversal.

## Explicit renewable spatial loop (NOT temporal renewal)

Use the following cycle of inward states:
    C = [(1,0,-1),(2,-1,-1),(1,-1,0),(9,-1,1),
         (18,0,0),(9,1,-1),(0,0,0)].
The return edge leads to the first state. The long coefficient block is [1,2,1,9,18,9,0] and the short edge block is [11,11,10,8,8,10,0]. Every edge satisfies the two signed equations. Two further return loops are
    A=[(1,0,-1),(1,-1,0)],
    B=[(1,0,-1),(2,-1,-1),(1,-1,0)],
with short edge blocks [11,0] and [11,11,0]. Concatenation is exact because all loops start at the same state. The last state of each loop has q+a-10b=0, and its outgoing edge to the start has short coefficient zero. Thus any number of copies of a concatenated loop P=C B^b A^a can terminate at the genuine center, with no dangling constraint.

For any integers m>=2 and proper positive divisor d of m, choose l=1+m*ceil(8/m)>=9, so gcd(l,m)=1. Write l-7=2a+3b with a>=0 and b in {0,1}; this exists because l-7>=2. Take P as above, repeat it n=9m times and put h=ln. Let Q,R be the repeated half-word and edge-word. The full long word is Q concatenated with reverse(Q). The full short word is R concatenated with reverse(R without its final zero). Its center is zero. Define c_i=a_i for i=0..h-1 and c_(W-1-i)=b_i for the same range, c_W=0. The ordinary pair transition equations give the signed identity above at every noncentral index, the center equality gives it at i=h-1, and r_(W-1)=0 gives the terminal. Consequently their exact integer value M is common.

For actual source numerals choose low digit floor(q/2), high digit ceil(q/2) at each mirrored pair, and likewise for r (center zero). These are genuine source lengths W and W-1: outer high digits respectively 1 and 6. Both sources are nonpalindromic because their exterior digit sums 1 and 11 are odd. They both map by the ORIGINAL reverse-and-add to M, not just to congruent numerals.

## Exact arbitrary rank

In either half of each baseline source the length-l digit block repeats 9m times. Because gcd(l,m)=1, each block position visits every exponent residue modulo m exactly nine times. The contribution is therefore 9 times its block digit sum times (10^m-1)/9, hence divisible by 10^m-1. The reversed half has the same repeated-block structure, so its residue sum is likewise uniform; shifting preserves its divisibility. The short center digit is zero so the two shifted halves can overlap there without any change. The common target is also divisible by 10^m-1 (the same repeated-block coefficient argument applies to Q and its reverse). This initial baseline is not a rank-gain claim.

To achieve rank gain, perturb two distinct mirrored pairs with the same phase. For the long source take i=1 (q=2, split 1/1), for the short take i=0 (r=11, split 5/6). Put s=dl, j=L-1-i for that source width L. At the low position i add one, at its high mirror subtract one; at low i+s subtract one, at its high mirror add one. Both pairs are exterior to the center, and the modified digits remain in 0..9 with positive high leading digit. Their folded words and exact common target are unchanged. The numeric perturbation from the rank-m baseline is
    Delta=(1-10^s)*(10^i+10^(j-s)).
It is divisible by 10^d-1. Since gcd(s,m)=d, gcd(10^s-1,10^m-1)=10^d-1. Put K=(10^m-1)/(10^d-1). If the modified source retained rank m, K would divide 1+10^e, e=(j-s-i) mod m. The multiplicative order of 10 modulo K is exactly m: it divides m, and every proper divisor of m is <=m/2 whereas K>10^(m/2). Thus 10^e=-1 modulo K forces m even and e=m/2. Also K<=10^(m/2)+1 would be necessary, forcing d=m/2. For the long source, e=-1-2i-d modulo m, since W=2ln is a multiple of m. The required e=d is impossible (m even and 2i+1 odd). For the short source e=-2-d modulo m, so e=d requires m dividing 2. Therefore for every m>=3 and proper divisor d, BOTH unequal-width sources are divisible by 10^d-1 but not 10^m-1, while their shared original next state is divisible by 10^m-1. For m=2 the long source gains rank and the short retains it; this is necessary because an odd-width source and its reversal agree modulo 11, and 2 is invertible modulo 99.

## Real physical carries and two-clock safety

The first seven long exterior coefficients are 1,2,1,9,18,9,0. In the forward ordinary normalization the low five output digits (outside inward) are 1,2,1,9,8. At the opposite end, the zero coefficient at index 6 resets the incoming high carry regardless of the interior. Thus high index 5 has digit 9, high index 4 digit 8 with carry 1, high index 3 digit 0 with carry 1, high index 2 digit 2 with carry 0, and high indices 1,0 digits 2,1. The high five digits outside inward are 1,2,2,0,8. This proves true target width W, high/low mismatch, and a reflected digit sum 16 at index 4. The ordinary next step M1 has no overflow (outer sum 2), yet necessarily has a carry at the sum-16 column, so the existing DecimalCarry.no_overflow_palindrome_has_no_carries theorem excludes its being palindromic. Both original sources, the common target, and its next state are safe. The long path has F,F and the short G,F, giving 2G-T=-2 or 0 for these actual two clocks.

## Renewal obstruction and exact missing hypothesis

The construction proves that the different-width barrier in inverse_width.md is a property of the old signed-contact endpoints, not a general rank obstruction. But signed coalescence does not create additional forward transitions. Any mixed-width target has long outer folded coefficient 1: in the signed telescoping equation the high padded short coefficient is zero, hence q_0=-c_(W-1)=1 (bounded signed carries follow from |q-r|<=18). Its units digit is therefore 1. Our next target M1 has units 2, so it cannot itself be another mixed-width target. A multistep genuine return with physical width replenishment is required; neither repeating the spatial loop nor choosing alternate split representatives supplies it. No all-time certificate or claim that these numerals are Lychrel.

The executed cross_width_rank.py checked 60 proper-divisor rank pairs with m=2..24, including full signed carry tapes, both exact widths, literal decimal reversals, both actual sources and M1, and the claimed rank conditions. The universal result follows from the equations above, not from the sample. CrossWidthRank.lean.txt is a local signed-carry algebra and explicit cycle draft only; Lean 4.19.0 unavailable in local runtime. Private workspace registration returned AGENT_LIMIT. Root README and current public references still have no accepted existence proof.
