# Exact binary target language for every reached growing palindrome

2027-01-02. Paper proof for original decimal reverse-and-add, with literal integer audit and an independently repaired and verified local Lean 4.19 arithmetic core. No all-time invariant or existence proof. Read requested d0c384a524a19522b45249c5908c39fd1d463bca (exact signed quotient and nonclosure), current reflected-hit-mask, exterior-charge-return, dynamic-signed-quotient-ledger, and issue 506. The prior two-step mixed grammar c6a5dac2 concerns G followed by a flat hit, whereas this result classifies the opposite FG case by the **target binary quotient word**, with an exact inverse and width-independent counting bound. No staggered-wall graph.

## 1. The phase restriction

Use original N>0, L=decimal width, q_i=a_i+a_(L-1-i) in [0,18], q symmetric, and e_0=0, e_(i+1)=floor((q_i+e_i)/10). Let F mean flat width and G mean width growth. A G palindrome requires q_i=11*m_i with m_i binary and symmetric, m_0=m_(L-1)=1. In particular its product equals 11 times the literal L-digit binary palindrome m, and an odd-length m has central bit 0 (the raw central q is even). This is the known exact 0/11 criterion used in reflected-hit-mask. For completeness: its necessity follows from the output palindrome equations, starting with units=leading=1, which forces q_0=11. With e_i=e_(L-i+1)=q_(i-1)/11 inductively, equality of output digits at i and L-i implies q_i-10e_(i+1)=e_(L-i). The right side is binary. The two carry recurrences for q_i rule out q_i=1 and 10; q_i=0 or 11 gives the next induction relation. Sufficiency is evaluation of the symmetric binary m times 11 (carry-free multiplication). After a G step the new leading digit is 1, so its outer pair sum is <=10. It cannot itself produce a G palindrome. Hence every G palindrome at time >=2 on any original orbit must be reached via FG.

## 2. Exact deterministic decoder

Let X -> P -> Y be FG with Y a palindrome. The true width of X and P is L, and Y=11K has width L+1. Let w be the literal length-L binary palindrome K. The raw pair sums q_i of X are unknown. At paired cut i define s=(u,v)=(e_i,e_(L-i)), with inner cut (a,b)=(e_(i+1),e_(L-1-i)), and x=q_i. Flatness sets the initial state 00. The pair sum of the two resulting P digits must equal 11*w_i, so the exact constraints are

    a=floor((x+u)/10), v=floor((x+b)/10),
    (x+u)%10+(x+b)%10=11*w_i.

For x in [0,18], all four carries binary, the following table is complete. Entry (inner state,x), dash means no solution.

| outer state | bit 0 | bit 1 |
|---|---|---|
|00|00,0|01,5|
|01|10,10|11,15|
|11|11,9|10,15|
|10|--|00,5|

Derivation: x<=8 has both outgoing carries zero and pair sum 2x+u+b; sum 0 or 11 forces x=0 with incoming sum0 or x=5 with incoming sum1. x>=10 has both outgoing carries one, pair sum 2(x-10)+u+b; this forces x=10 with incoming sum0 or x=15 with incoming sum1. x=9 gives pair sum 18-9(u+b), so only incoming sum2 qualifies. Exhausts every local possibility. The actual leading bit is 1, hence first x=5, state 01. This also gives actual intermediate caps 6 and 5.

Scan the first floor(L/2) bits of w from the outside inward, starting at 00. For L even accept precisely diagonal final state 00 or11, since the two carries at the same cut must agree. For L odd require central bit0 and final state 00 or01, giving central raw x=0 or10 respectively: the equation x+u=10v with even x excludes the other two states. Reflect the decoded pair sums to complete q. This is a unique q for every accepted w. It is a genuine center condition, not a projected prefix language.

Conversely take any accepted w. Split each decoded q_i into two decimal digits, with the high digit of the outer pair nonzero. The center, when present, is q_m/2. Concatenate to obtain X of true width L. The locally specified carries join through the exact center; starting e_0=0, they must be the unique actual ordinary carries. The terminal e_L=0 forces F, and monotonicity of X+rev(X) ensures the width remains L. P has raw pair sums 11*w_i, hence the next step is a G palindrome Y=11K. In particular P is nonpalindromic: its leading digit is 6 and its units digit is 5. X is nonpalindromic because q_0=5 is odd. Every accepted target has a two-step first positive palindrome hit with no assumed cap or center length.

## 3. Divisible-11 roots: exact feasibility with no lost masks

The decoder is complete for the divisible-11 sector as well. If L is odd, reversal preserves residue mod11 for every width-L word (including zeros), both inputs to the two steps have odd width, so Y congruent to 4X mod11. As Y=11K, every split X is divisible by11.

For even L put m=L/2, choose low digit l_i in [max(0,q_i-9),min(9,q_i)] with the outer upper bound additionally reduced to q_0-1=4. The alternating digit sum is the sum of (-1)^i*(2*l_i-q_i). Each pair contributes an arithmetic progression with common difference2, so the complete feasible interval is an arithmetic progression with difference2; this gives an exact constructive modular split test. In fact every accepted word passes. If some q_i is 9 or10 then that pair has at least 9 possible splits, and the outer q_0=5 has five: their Minkowski sum alone has at least 13 consecutive step-two values and covers every residue mod11. Other pairs can be fixed arbitrarily. Otherwise q_i is 0,5 or15; q_i odd iff w_i=1. Each bit1 toggles the parity u+v, and bit0 preserves it, by the table. The even center acceptance is diagonal, so the half has an even number of ones. Choose alternating digit-sum contributions +1 and -1 in equal numbers (both choices are legal even at the first pair); zero pairs contribute 0. This realizes residue0. Thus the exact decoder is also sufficient for a positive finite divisible-11 source, without needing any leading padding.

## 4. Exponentially restricted target set and explicit strict separation

Let the states be ordered 00,01,11,10 and let
    A = [[1,1,0,0],[0,0,1,1],[0,0,1,1],[1,0,0,0]].
For L=2m>=2 the exact count of reachable FG target masks is row01 of A^(m-1) dotted with (1,0,1,0); for L=2m+1>=3 use (1,1,0,0), with fixed central zero. These count distinct target integers, not split multiplicities. A^3 times the all-ones column is (7,5,5,4), so each block of three scanned bits has at most seven extensions. Writing m-1=3j+r, r<3, the number is <=7^j*2^r. As a fraction of the 2^(m-1) possible symmetric binary masks (central zero for odd width), this is <=(7/8)^j, tending to zero. This is an all-width exact target-language bound, not an orbit distribution assumption.

For example every mask beginning 100 is forbidden (01 ->10 on the second bit, then no zero edge). This rules out genuinely reachable direct G palindromes from having a G hit after two or more steps. For every r>=0 take the half mask 1001 followed by r zeros, reflect it, and let K be its literal integer. The literal source X=5005 followed by 2r zeros followed by 6006 is positive, even width, divisible by11 (alternating sum zero), with raw pair sums 11 times this binary mask. It gives the direct G palindrome 11K. But no original orbit can reach this same Y via a G step at positive time >=2, since GG is impossible and FG rejects the prefix100. This does NOT exclude a flat last step into Y.

## 5. Executed controls and next mathematical obligation

Exact local table enumerated over all 304 (u,v,a,b,x) combinations. Literal original two-step audit of 181818 positive multiples of11 below 2000000. All G hits matched the unique decoder; 108 hits (5,4,45,54 at widths 3,4,6,7). Exhaustive enumeration of all binary symmetric target masks for lengths 2..22, followed by actual divisible-11 split construction and two-step reversal for every accepted mask: 528 constructed witnesses; all passed. Counts for widths 2..22:
    0,1,1,0,2,1,3,3,5,5,9,8,16,14,28,25,49,44,86,77,151.
These finite checks corroborate the analytic all-width proof, not a claim of infinite avoidance.

The forward constructive obligation is still to preserve a witness of nonmembership in the actual hit language (and exclude F hits) over a genuine finite seed. The count bound alone cannot establish this: a deterministic many-to-one orbit is not a uniform sample. This supplies a smaller exact backward bad set for a variable-calendar compensated-borrow construction, rather than assuming compensation remains nonnegative on all clocks. The original local draft had no kernel check because lean/lake were unavailable locally. Independent repair of `Core.lean` at blob `6af6cd16a29304fbf4f3e9dfcc09dca7ecbb1248` now passes strict Lean 4.19.0 and official `lean4checker` for all five local arithmetic/count endpoints, using standard axioms only. The complete physical inverse, word assembly, width, and divisible-11 split proof remain paper-only above; no original-word Lean adapter or all-time invariant is asserted. Serotine registration returned AGENT_LIMIT. No Work/Codex or paid credits used. Public existence remains open and current issue506 does not contain a complete checked existence proof.
