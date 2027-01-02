# Odd-rank carry chains: a variable-rank obstruction, and growth-clock safety

2027-01-01, Serotine researcher 1151. P196 remains unresolved. This is a new paper proof and uncompiled arithmetic Lean 4.19 source drafts, NOT a kernel-accepted decimal existence result. No workflow or paid runtime was started. The physical carry aggregation into the abstract Lean chain, and the remaining decimal digit-list adapters, have not been formalized. No replacement of the ordinary reverse-and-add map is used.

## 1. Exact actual-width aggregation

Write an actual positive integer n in little-endian decimal digits x_j (0 <= j < L), leading digit nonzero. Set q_j=x_j+x_{L-1-j}. Ordinary reverse-add has carries c_0=0, c_{j+1}=floor((q_j+c_j)/10) in {0,1}, and output digits y_j=q_j+c_j-10c_{j+1}, with y_L=c_L. If c_L=0 this is just a leading zero for accounting; if c_L=1 it is the actual extra leading digit. Thus L' is L or L+1. Trailing zeros of n cause no exception to this formula.

For any rank p>0 let X_i, Q_i, Y_i, U_i denote sums of x_j, q_j, y_j, c_j over positions congruent to i mod p, using the entire c_0,...,c_L and y_0,...,y_L. Indices of these aggregates are cyclic. Then exactly

    Q_i = X_i + X_{L-1-i},
    Q_i = Q_{L-1-i},
    Y_i = Q_i + U_i - 10 U_{i+1}.

The last identity includes the terminal growth carry, without a cyclic carry assumption on the original digits. Write C=sum_j c_j=sum_i U_i. Ordinary digit sums obey S(y)=2S(x)-9C. A balanced rank-p mass m state means X_i=9m for every i, implying divisibility by 10^p-1 and S(x)=9pm. This is stronger than arithmetic divisibility alone at unbounded block counts. Folded balance Q_i=18m is enough where explicitly used below.

## 2. New unrestricted carry lower bound

Suppose the DESTINATION is balanced at any odd rank p=2r+1, with any mass. Since Y is constant and Q is symmetric about L-1, T_i=U_i-10U_{i+1} is symmetric about L-1. Rotate indices by a satisfying 2a=L mod p (exists because p is odd), and write u_j=U_{a+j}, with u_p=u_0. Then T_j=T_{p-1-j}, so

    u_j + 10 u_{p-j} = 10 u_{j+1} + u_{p-1-j}       (0 <= j < r).

The reflected pairs are (u_j,u_{p-j}); start at (u_0,u_0) and advance j to r. The recurrence preserves whether a pair is zero because its weights are strictly positive. Also if a+10b=10c+d and 11 divides a+10b, then 11 divides c+10d: the two weighted values are negatives mod 11. The first weighted pair is 11u_0, hence every pair has this divisibility. If C>0, all pairs are positive and u_0>=1. A positive pair of sum one cannot have its weighted value divisible by 11 (it would be 1 or 10). Therefore each of the r disjoint noninitial pairs has mass at least two.

    C = u_0 + sum_{j=1}^r (u_j+u_{p-j}) >= 1+2r = p.

Equality forces u_0=1 and every pair (1,1), i.e. U_i=1 throughout (the other sum-two pairs have weighted values 2 or 20, not divisible by 11).

This proof imposes NO upper bound on the block count, carry aggregates or actual source width, and includes both F and G. It is also independent of the source having a balanced rank.

### Mass-one rank cannot increase

If the source has balanced mass one at odd rank P and the destination has balanced mass one at odd rank p, the ordinary digit-sum equation gives 2P=p+C. Thus C is odd and positive, and the preceding theorem gives C>=p, so p<=P. At equal rank C=p and the carry profile is exactly one in each residue. This is valid with arbitrary variable block count and all actual growth clocks. Even a same-next gauge cannot evade it when both actual endpoint digit masses meet the hypotheses.

An infinite orbit balanced at odd mass-one ranks at *every* clock must eventually use a constant rank, have constant digit sum and have one carry per residue. This does not exclude an unbounded-width constant-rank sparse orbit. It excludes an increasing odd-rank renewal at every clock with mass one.

General source/destination balanced masses m,m' give p(m'+1)<=2Pm whenever C>0. The bound uses no source occupancy restriction.

## 3. GLOBAL obstruction for every-clock balanced odd mass with at most four padded blocks

The stronger exact result for arbitrary variable ranks and bounded block count follows from the same aggregate identity, not a one-hot graph or finite cap search.

Suppose a destination is balanced at odd rank p, and every U_i is in [0,9]. Equality

    U_i-10U_{i+1}=U_{L-1-i}-10U_{L-i}

forces both reflected differences zero, since an integer of absolute value at most 9 cannot equal a nonzero multiple of 10. The two reflections are about L-1 and L+1, so their composition is translation by two. As p is odd the carry profile is constant, say U_i=c and C=pc. This applies at *all* true widths: if the destination width is at most 4p, the number of carry indices 1,...,L is at most 4p, so U_i<=4. (c_0=0.)

Let M=Pm be the old effective mass and M'=pm' be the new effective mass, with P,p,m,m' all odd and positive. The ordinary digit-sum law gives

    2M = p(m'+c).

Since both effective masses are odd, C is odd and positive. Since p is odd, m'+c is even and d=(m'+c)/2 is a positive integer. Then M=pd and d is odd, so

    M'/M = m'/d.

If m'=1, d>=1. If m'=3, c>=1 implies d>=2, hence d>=3 by oddness. In either case M'<=M. In particular if destination balanced mass is odd and its actual width is at most four rank blocks, then its mass is 1 or 3 (each residue has at most four digits). Thus any hypothetical infinite orbit with these assumptions at EVERY ordinary clock has M_t<=M_0. Since p_t<=M_t, its actual width L_t<=4p_t<=4M_0. This bounds the positive integers in the orbit, contradicting their strict increase n+reverse(n)>n. The proof allows arbitrary rank switches, block-count switches up to four, endpoint and centre digits, and the extra growth carry.

More generally under the same carry-bound condition, every genuine increase of effective mass between positive odd balanced ranks needs destination mass at least 5. Merely increasing rank by changing block grouping does not suffice. This theorem does not exclude intermittent unbalanced clocks, higher masses, or arithmetic-only rank divisibility with nonuniform column sums.

## 4. Independent all-width growth-palindrome exclusion for small folded mass

Assume SOURCE folded rank-p balance Q_i=18m at any odd p, 1<=m<=4. Let A=max U_i. Nonnegative output aggregate at the preceding index gives 10A<=18m+A, hence A<=2m<=8, irrespective of the block count. In fact A=2m would propagate maximality backwards to every class and force all output aggregates zero, impossible for a positive output.

Suppose an actual growth occurs, c_L=1, and its output is literally a palindrome of width L+1. Then Y_i=Y_{L-i}; since Q_i is constant, the same bounded-difference/two-reflection argument, now with reflection L-i, forces U_i=c throughout. Actual growth implies 1<=c<=8.

Use ordinary first moments: Q=sum q_j=18pm, H=sum j c_j, C=sum c_j=pc. Symmetry of q gives 2 sum j q_j=(L-1)Q. Exact output digit sum and first moment are

    sum y_j = Q-9C,
    sum j y_j = sum j q_j - 9H + 10C.

A literal palindrome of width L+1 satisfies 2 sum j y_j = L sum y_j. Combining gives

    Q=(20+9L)C-18H.

Uniform carries imply H divisible by p: write each j=i+pk; then H=c*p*(p-1)/2 + p*sum k c_j, divisible by odd p. Divide the identity by p and reduce mod 9:

    18m=(20+9L)c-18(H/p),
    2c=0 mod 9.

Hence 9 divides c, contradicting 1<=c<=8. Thus every G successor of an odd-rank folded-balanced state with mass at most four is nonpalindromic, even with arbitrarily many blocks and an odd destination width. This is a genuine growth safety result, not the trivial same-width F criterion. It provides no closure or guarantee for subsequent F clocks.

## 5. Arithmetic-only first upward reembedding obstruction (no balance needed)

Let p>=3 and p'>p be odd, Q=10^p, and assume the actual source width L<=2p+1 with both n and reverse(n) divisible by Q-1. An alleged destination divisible by 10^{p'}-1 must be a positive multiple of

    B=lcm(10^p-1,10^{p'}-1)
     =(10^p-1)(10^{p'}-1)/(10^g-1), g=gcd(p,p').

Both ranks divided by g are odd, so p'-p>=2g. The destination is <2*10^{2p+1}. If p'-p>=4 then p'-p-g>=3 and B>2*10^{2p+1} (each numerator factor is >=0.999 of its power of ten, denominator <10^g). If p'=p+2 then g=1 and B=(Q-1)(100Q-1)/9. For Q>=1000, 10Q^2<B<20Q^2<2B. Thus only candidate is B itself, a genuine G output of width 2p+2. Its decimal expansion is 1^(p-1)0 99 8^(p-1)9. It begins 11 and ends 9. But an actual G output ending in 9 has q_0=9 (q_0<=18), and terminal carry 1 requires the high incoming carry to be 1, hence its second leading digit is 0. Contradiction. This excludes the first low-width upward odd-rank bridge even for arithmetic-only divisibility; no claim at higher source widths.

## Evidence and next research target

- OddRankCarryChain.lean.txt: abstract pair-chain and arithmetic carry bounds, moment obstruction.
- FourBlockNoGo.lean.txt: abstract odd-cycle uniformity, odd effective-mass nonincrease, increasing bounded-orbit contradiction.
- Neither file has been compiled in this runtime; Lean and elan are absent and external toolchain host DNS resolution fails. The snapshots deliberately use .lean.txt outside the active registry. The physical bridge and full original predicate instantiation remain proof obligations for the Lean version; no accepted theorem or Lychrel witness is claimed.
- The strongest remaining rank-renewal target is a true higher-mass or nonuniform arithmetic-only corridor, or a multistep reembedding with unbalanced intervening clocks. The all-time four-block balanced-odd-mass strategy, even with variable rank and all widths, is impossible. Finite horizon simulations do not resolve this.
