# Rank-bearing same-next aliases across the ninth-clock loss

2027-01-02. Extends the exact seven-clock construction (independent_seventh_charge.md, immutable main 9fd29098…) and its two-clock continuation (after_seventh_growth.md). It also gives a distinct nonuniform alias selector from the uniform alternating signed corridor of 337420f09cd7c22404578a3c56c5571907ae601f. The result is a **finite same-next rank repair and rank increase without enlarging this source**. It is not a claim of actual temporal rank gain, an indefinitely regenerating orbit, or decimal Lychrel existence.

Let m≥3 be the retained rank in the seven-clock construction, Q=10^m−1. Let its low block have length L and be repeated N times (with the specified internal slot replacements), W=2NL, h=NL. Thus L is a multiple of m, N≥Q, each block starts and ends C, and each immutable C/C join at p=jL, j=1,...,N−1 lies strictly in the low half. The reflected copy of the entire block word is mandatory. M7=11V, M8=A(M7) and M9=A(M8)=11D with the exact reduced D obtained in after_seventh_growth.md. M9 has true odd width w=W+3, leading9, units8, and is nonpalindromic. M7,...,M9 are all divisible by99: M7 is divisible by Q (hence9) and11; the exact reflected charge identities show M8 and M9 retain99. When m≥16 the prescribed allocation loses Q at both M8 and M9, as proved in that source. No actual forward rank recovery is assumed here.

## 1. Exact physical adjustable pairs at each immutable join

At a low C/C join p, before the second C, the palindrome V has local digits (units first from p−2) 9,9,8,5,4,4,1,9,9,8,4,4. The boundary8 is from X endpoints5 and8; the following B is the immutable block-first B. In the exact D decoder the adjacent raw sums of V near p are

    r_(p−1),...,r_(p+9) = 18,17,13,9,8,5,10,18,17,12,8.

The only multiplication tie there is r_(p+2)=9, with low outgoing1 (previous13) and high outgoing0 (next8). The M7 raw at this position is s=9 and its neighboring s are7 (left) and17 (right), so the actual growth carry outgoing low0/high1. This gives the exact D zero at p+2 and the reflected nine. All the neighboring s used below are strict. Thus the D digits around the join and their reflected counterparts, written in the same low-axis coordinates, are

    index        p−1  p  p+1 p+2 p+3 p+4 p+5
    D low         9   7   7   0   8   2   1
    D mirrored    9   7   7   9   8   2   1.

In M9=11D, reflection is now one further digit shifted: raw pair at column i of M9 uses D adjacent sums at i and the corresponding reflected adjacent sums of D. At i=p each such sum is16, so both product outgoing carries are1. The high incoming bit is1, since the next reflected adjacent sum is14. The low incoming may be either bit. Hence the two digits at p and w−1−p sum to 13 or14 exactly. No center or arbitrary incoming guard is substituted here. These are genuine ordinary indices p<h, and the two mirrored indices of every join are distinct from all other join pairs, the exterior, and the true center.

For sum13 choose midpoint split (low,high)=(6,7), for sum14 choose (7,7). Both permit every displacement t in [-2,2], changing the two digits to (low+t,high−t). The two decimal digits stay in [0,9], raw pair sum unchanged, actual numeric change

    Δ = t(10^p−10^(w−1−p)).

Since w is odd, the exponent difference is even, so every such samefold repick changes the integer by a multiple of99. The same is true for initially setting each pair to its midpoint. Changing internal paired digits preserves the original leading digit9 and trailing digit8. All aliases are nonpalindromic (outer raw sum17 is odd), true width w, and have the **exact same original next state** A(M9), since every raw column sum is identical in the actual width. This is a two-source coalescence at the same width, not a rescaling of a numeral.

## 2. Repair the original lost rank

All p=jL are congruent0 modulo m, and w−1=W+2≡2. Each displacement t therefore changes the residue modulo Q by −99t. Put all joins at their midpoints to form a representative n*. It is still a positive samefold alias divisible99. Let R=Q/gcd(Q,99). Solve 99u≡n* mod Q, which is possible because gcd(Q,99) divides n*, with 0≤u<R. There are N−1 joins and at least two units of positive displacement per join, so their total positive capacity is ≥2(N−1)≥R−1. Distribute u among them in increments0,1,2 and make the corresponding changes. The resulting positive nonpalindromic width-w representative is divisible Q and shares the exact next state of M9. Hence the earlier rank loss at M9 is not a loss of all rank-m representatives in its safe common-next component. It is still a loss at the actual M9.

## 3. Higher-rank alias repair using bounded controls

Fix any integer e≥1 with gcd(e,L)=1 and 45e≤N−1. Put Qe=10^e−1, a=(w−1) mod e, and work in the residue ring modulo Qe. When e=1, the construction below is read in the trivial ring as usual; the useful ranks are larger. The join residues jL modulo e cycle through every residue once per e consecutive indices, because gcd(e,L)=1. There are at least45 independently adjustable low join positions of each residue. Select 45 per residue (all selections are disjoint; mirrored high positions are distinct and lie in the other half), set them to midpoint, and call the resulting representative n*. Other joins can remain as in the actual M9. Again n* is divisible99.

Let the phase coefficient be F_j=10^j−10^(a−j), with indices modulo e. Powers with negative exponents here are modular inverses only, never physical positions. Then the exact identity in the ring is

    F_(j+1)−10F_j = 99·10^(a−j−1).

Because gcd(99,Qe) divides n*, solve 99K≡−n* modulo Qe and choose 0≤K<Qe/gcd(99,Qe). In particular K has a padded e-digit decimal expansion K=Σ k_r 10^r, 0≤k_r≤9. Using the generator identity on each digit gives

    99K ≡ Σ_j u_j F_j,    u_j=k_(a−j)−10 k_(a−j−1),    −90≤u_j≤9.

Every j has 45 physical midpoint pairs, each allowing independent signed displacement −2,−1,0,1,2. Their total displacement can realize every integer in [-90,90] (take as many ±2 as necessary, then a ±1 if needed, fill remaining pairs with zero). Assign the exact u_j at each phase. The resulting integer equals n*+Σ_j (physical pair changes); its residue is n*+99K≡0. This is an explicit positive width-w nonpalindromic rank-e samefold alias of M9 and shares A(M9) literally. The construction uses no simultaneous modular scaling hypothesis, no arbitrary new stock, and no unproved feasibility of the physical digit splits.

There is always a strict higher-rank choice in the existing stock. The block layout has fixed initial CB length10, six slot lengths totaling33, six B guards of total18, a final C length7, and seven padding lengths each at most m+1 from the earlier rule. Thus L≤75+7m, while L≥m because it is a positive multiple of m. For m≥4 take e=L+1, coprime to L and >m. Then

    45e≤45(76+7m)≤10^m−2≤N−1.

The middle inequality holds at m4 and by elementary induction taking m→m+1. For m3 the specific immutable layout has L78 (the only r=1 pads are replaced by length4), and N≥999; take e5, coprime to78 with 225≤998. Thus every original rank m≥3 has a strict higher-rank representative in the component of its actual rank-losing M9, even without adding initial finite stock. Larger e in the indicated coprime range are equally supported, but this is not an infinitely growing rank on one fixed root: N and width w stay finite. A later genuine renewal with preserved admissible joins and a new physical width is a separate obligation.

## 4. Full-role obstruction and the verified shared next state

The higher-rank alias theorem does not make a representative an instance of a different full raw grammar. In particular the C/C join calculation supplies more than capacity. At p+1..p+5 the low adjacent multiplication sums for 11D are [14,7,8,10,3], and the reflected sums are [14,16,17,10,3]. The exact incoming carries from these neighboring strict sums (and the next reflected10 at p+6) give M9 raw values

    q_p..q_(p+5) = [13 or14,10,15,16,0,8].

The original signed-loop common target M0 raw alphabet is {1,2,3,4,9,16} (see compensated_m7_transport.md). Thus even apart from the exterior mismatch, no rank-repaired samefold representative of M9 has the entire raw profile of that target; the immutable joins themselves contain forbidden 13/14. This obstruction would survive any altered exterior cap preserving the join physics and width alignment. The uniform alternating-corridor Y raw alphabet {3,9,15,0} likewise cannot equal it. M9's actual next state M10 is forced growth (head17); the local strict-source G law on q_(p+2)=15,q_(p+3)=16 gives new q_(p+3)=(15−9)+(16−9)=13, still forbidden by old M0. The samefold repicks cannot change any of these future raw values.

The exact actual M9 exterior is [17,5,6,11,9,8], since D exterior [8,4,8,7,2,1,9,7,5] agrees at both ends. At the true C/c center D has central pair4,4, then outward pairs9,9;1,1;2,2;7/8. In 11D the true center digit is9, hence folded doubled center18. The last three ordinary M9 sums are [8,1,7]. At the innermost ordinary pair the adjacent product sums are13 on both sides, yielding4 and3; at the next they are10 on both sides, giving0 and1. At the next they are3 on both sides plus incoming1, giving4 and4. For the lower incoming bit, the preceding adjacent sum is 7+2=9 or 8+2=10; in the first case a matched prior C interior reduced9+7 produces strict16, so the tie transmits1. In the other case10 is strict high. Thus the result is independent of the preceding A/B guard. In the actual next G, q4=9 has opposing directed carry behavior (incoming low from q3=11; high incoming0 from q5=8), so the new even width w+1 has raw exterior [8,13,11,8,1] and tail [9,8,16]. The new state is literal nonpalindrome with leading1 units7, and is the exact common next target of every repair above. Any literal trailing-zero palindrome source of rank ≥2 cannot share that M10 fold, since q1=13 would be an unpaired digit; at lag1 the required first five palindrome digits would be 8,5,6,2,−1, impossible. The next F is forced by outer head8, but no continuing positive full-role recurrence into the old signed or Pal family is shown. This is not an exclusion of general signed nonpalindromic quotients, unequal-age corridors, or later dynamic role switches.

## Verification and scope

NinthClockAliasRank.lean proves local raw/capacity, integer pair-change, modular generator algebra with explicit witnesses, bounded displacement distribution for 45 pairs, stock inequality, local join markers and lag-one obstruction. Physical original carry reconstruction and the modular residue-cycling/whole-word alias adapter are the unrestricted paper arguments above, not an imported original Lean proof. Exact source blob 65d0eedc42325fb677bba675f76359d185296e11 passed strict Lean 4.19.0 (`-t0`, warnings as errors) and official `lean4checker`, exit0, all thirteen printed endpoints standard axioms only.

The standalone ninth_clock_alias_check.js reconstructs M7 and D from the already verified two physical plans at m3 and m4, verifies literal M7→M8→M9, checks all join raw sequences/markers, then constructs both old and higher rank aliases and verifies every raw column and exact literal shared M10 numeral. Results: m3 W155844,L78,N999, M9 width155847 with residue711 mod999; constructed e3 and e5 (225 used join pairs, largest absolute coefficient73), shared M10 width155848. m4 W1679832,L84,N9999, M9 width1679835 residue891 mod9999; constructed e4 and e85 (3825 used join pairs, coefficient magnitude90), shared M10 width1679836. All actual widths, outer nonpalindromes, raw profile and rank checks pass. No later literal trajectories were taken.

The latest uniform Y rank alias fiber is compatible in spirit but not its source role: width and full raw grammar, not merely divisibility, determine the actual next state. Free split choices disappear after coalescence, so a second temporal regenerated cycle remains missing. No complete Lychrel existence proof.
