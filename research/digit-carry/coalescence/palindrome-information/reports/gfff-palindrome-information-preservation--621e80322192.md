# GFFF palindrome-hit information preservation and finite-root entropy obstruction

Analytical checkpoint (not Lean-compiled, not an existence proof), 2027-01-01.
Reference: exact whole-number GFFF normalization blob 945823ffce88f1fe003ad4069e25209744835bc8. No fixed stationary cap sweep or horizon search is used.

## 1. Exact flat-palindrome equivalence

Let an actual width-L decimal integer have digits d_i, low first. Put q_i=d_i+d_{L-1-i}, c_0=0, c_{i+1}=floor((q_i+c_i)/10), and y_i=q_i+c_i-10c_{i+1}. All carries are binary. A true flat step is c_L=0.

Claim: in a flat step, the actual output is a palindrome iff all q_i <= 9 iff all c_i=0.

For the nontrivial implication, symmetry of q and y gives c_i=c_{L-1-i} by reducing modulo 10 (their difference is at most one). The carry recursion then gives c_{i+1}=c_{L-i}. At i=0 this yields c_1=c_L=0. For 1<=i<L the first equality gives c_{L-i}=c_{i-1}; hence c_{i+1}=c_{i-1}. Both initial carries vanish, so all vanish. The converses are direct. The odd true center is covered by the same recurrence.

Thus on the entire flat-palindrome-hit locus the map on folded raw states is exactly q -> 2q, with the actual center digit doubled. Its inverse on its image is componentwise division by two. There is no necessary quotient-information loss at the hit itself.

## 2. Actual GFFF block with k arbitrary bits surviving the palindrome hit

For any k>=0 and b=(b_1,...,b_k) in {0,1}^k, take the folded raw word
  Q0 = [10,4,6,4,1,0,0] ++ b ++ [0,0],
with true odd center digit 0. This is realized by a positive ordinary integer: its first/last digits are 5/5; all other high-side digits are the corresponding q_i, all low-side digits are zero, and the center digit is zero. Its true width is 2k+19.

Extend b by b_0=b_{k+1}=0 and write u_j=b_{j-1}+b_j (1<=j<=k+1). Let U denote that list; entries are in 0..2. The exact complete folded raw rows, including the actual center geometry, are:

  t=0: [10,4,6,4,1,0,0] ++ b  ++ [0,0] (odd, center 0)
  t=1: [1,5,10,10,5,1,0] ++ U  ++ [0,0] (even)
  t=2: [2,11,1,1,11,2,0] ++ 2U ++ [0,0] (even)
  t=3: [5,2,3,3,2,5,0] ++ 4U ++ [0,0] (even)
  t=4: [10,4,6,6,4,10,0] ++ 8U ++ [0,0] (even, actual palindrome).

Here scalar multiples of U are componentwise. Proof: in the first addition, q0=10 gives a carry on both outer sides, and all other raw coefficients are at most 6. The interior carry stops immediately; the new outer digits are 1 and 0. The shifted high-side output gives q'_i=q_{i-1}+q_i away from the first two pairs. This produces U and the displayed prefix. The two zero pairs and true zero center give the last two zero pairs after actual odd-to-even growth. On the first flat row only indices 2 and 3 are high (10), and on the second flat row only indices 1 and 4 are high (11); each high coefficient emits a 1 carry, all other coefficients emit 0 regardless of incoming carry. For a flat step at an ordinary pair i the next raw coefficient is
  (q_i+l_i) mod 10 + (q_i+h_{i+1}) mod 10,
where l_i is the carry from the preceding lower digit and h_{i+1} the carry from the following inward higher digit. Applying this rule gives the displayed two flat rows. The payload never exceeds 8 before the final step, so it creates no carry; its guard remains zero. The leading raw coefficients 1,2,5 in those three steps are <9, hence no growth. All coefficients in t=3 are <=8; the preceding flat-palindrome equivalence proves that t=4 is an actual palindrome, not just an even-raw state. The first and third images have mismatched endpoints, and the second has unequal digits at pair 1 (one carry enters from q2). The exact clock is GFFF.

The endpoint determines U by dividing its payload raw coefficients by eight, and determines b recursively by b_j=u_j-b_{j-1}. Thus all 2^k initial choices have distinct actual palindromic endpoints, and by determinism the four-clock channel is injective at every intermediate time on this family. This is a universal parametric arithmetic argument, not a simulation extrapolation. An ordinary-decimal sanity check for b=(1,0,1,1) is:
  546410010110000000000000005
  1046410010110000011010014650
  1610510111210000121110161051
  3112120222420000242220311212
  5233250444840000484440523325.
The last numeral is a palindrome. This is a single p5-self block, not an indefinitely returning p5-self construction; the terminal prefix changes.

## 3. Global restriction on full-shift information arguments

Every finite physical seed determines one entire future stream, with no further independent choices. In particular, for fixed maximum root width M there are finitely many possible length-T head streams, bounded independently of T. A raw-quotient bound for mature q0=10 roots of width L>=2 is 19^(floor(L/2)-1) times (10 if L odd else 1). The total over 2<=L<=M bounds streams from these roots (allowing one extra factor of two if an external previous-bit label is retained; an actual head stream does not need it). This holds regardless of the number of later growth clocks. It follows from the exact deterministic reverse-add of the symmetric raw coefficients, including the true center.

More generally let any probability law be supported on countably many finite physical seeds, and let X be a deterministic binary observation stream from the original orbit (pad failed paths with a fixed binary rule if needed). Its entropy rate is zero, even for an initial seed law of infinite Shannon entropy. For epsilon>0 choose a finite set F of R seeds having probability >=1-epsilon. With E the membership indicator, the entropy chain rule gives H(X[0:T]) <= 1+log2(R)+epsilon*T. Divide by T, take limsup, then epsilon->0. Thus an actual finite-input law cannot sustain a positive asymptotic rate of independent random temporal bits. Widening only increases available state capacity, not information injected into this deterministic evolution.

These two conclusions invalidate a direct proof that (a) each palindrome visit consumes a positive amount of independent raw information, or (b) arbitrary finite temporal tapes automatically produce an infinite physical tape from a fixed finite-root family. They do not preclude an autonomous zero-entropy stream, a stronger joint carry/center invariant, or a finite-root construction for one selected stream. A new resource must be defined that uses actual global carry/center feedback and cannot survive the explicit palindrome-hit family above, or must be restricted to a separately proved invariant recurrent class. No total palindrome-visit bound or decimal Lychrel seed follows from this checkpoint.
