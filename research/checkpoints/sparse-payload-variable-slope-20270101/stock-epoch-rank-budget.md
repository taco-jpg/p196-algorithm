# All-clock centered-stock rank budget and renewal gate
2027-01-02 Pacific. Paper derivation, exact BigInt regression, uncompiled Lean arithmetic layer. No all-time witness, no kernel acceptance. Original Lychrel196.step unchanged.

## Definitions and theorem
For positive integer n let w be its true decimal width, q_i=d_i+d_(w-1-i) its raw symmetric tape in LSD order, and K(n) the length of its maximal centered raw-18 interval (zero when no central 18). Equivalently this is the maximal centered ordinary 9 run in n, because q_i=18 iff both digits are 9. Let y=step(n), W=digits(y)=w+g, g in {0,1}, and K'=K(y).

Whenever K>0:
* G (g=1): K'=K-1 exactly.
* F (g=0): K'=K or max(0,K-2) exactly.
Consequently w+K is nonincreasing along EVERY uninterrupted positive-stock epoch, with width growth exactly paid for by stock loss. An initial K>0 is exhausted within 5K clocks, independently of the exterior payload or intervening factor loss.

For any positive preimage n of a target y, and any rank e>w/2 with (10^e-1)|n, even if the factor is lost at y:
  2e <= W+K(y)+2.
If K(y)>0, the only possible ranks, for either true preimage width, are (W+K(y))/2 and (W+K(y))/2+1. This is a necessary test, not a sufficient alias construction. Moreover, if K(n)>0 and (10^e-1)|step(n) for e>w/2, then necessarily e=(w+K(n))/2.

## Exact physical stock transfer
Use ordinary carries c_0=0, c_(i+1)=floor((q_i+c_i)/10), output r_i=q_i+c_i-10c_(i+1), plus leading 1 in case G. Let a=(w-K)/2. On raw18, outgoing carry is 1; digit is 9 except the first digit at a, which is 8+c_a. For F, if c_a=1 the whole K stock becomes ordinary nines; it cannot extend at its outer boundary x=q_(a-1)<18: x<=8 cannot feed carry1 into a, x=9 gives reflected output0, x>=10 gives reflected output x-9<=8. If c_a=0 the first low digit is8, the remaining K-1 digits are9; their true centered run is K-2 (or 0 for K=1). No outer extension crosses the non-nine boundary. If a=0 the whole source is all nines and F is impossible.

For G the new centered interval [a+1,w-1-a] consists of exactly K-1 nines, with empty interval allowed. At the next pair (a,w-a), if a=0 the high digit is the new leading1. Otherwise x=q_(a-1) has high incoming carry1. If x<=8 then c_a=0 and the two digits are 8 and x+1<=9. If x=9 the high digit is0; if x>=10 the high digit is x-9<=8. In all cases the pair is not 9,9, including K=1. This verifies true center, both width branches and the actual carries, not a padded or recoded transition.

During F the positive outer raw sum q0<=9 becomes q0'=2q0+c_(w-1)>=2q0. Thus at most four consecutive F clocks occur (q0>=1 and after four F it is >=16); every G consumes one stock cell. At most 5K clocks suffice to exhaust stock. The argument is uniform in physical width and stock size.

## Factor-losing aliases across BOTH possible widths
Write n=D(10^e-1). For w/2<e<=w, D<=10^(w-e). Indeed D>=10^(w-e)+1 would give n>=10^w+10^e-10^(w-e)-1>=10^w. Let h=w-e. Then n=(D-1)10^e + (10^e-1-(D-1)), an h-digit padded high cap, 2e-w ordinary nines, and its h-digit digitwise complement. If h>0, the true high digit is positive, so the outer raw sum q0>0. Raw complement gives q_(h-1)=18-q0<18. Hence K(n)=2e-w EXACTLY. For h=0 the all-nine word gives the same identity. This does not assume any divisibility of reverse(n) or step(n).

By stock transfer, W+K(y) equals 2e for G and F retention; for F shrink it is 2e-2 except singleton exhaustion, when it is 2e-1. This proves the bound for every preimage width, without reconstructing the alternate width or assuming that it exists. If K(y)>0, singleton exhaustion is excluded, giving exactly two candidate integers. If K(y)=0 the upper bound remains valid, including an odd-width singleton. No alias substitution is allowed in the physical orbit.

## Actual next-state divisibility, including factor loss at the source
Suppose K(n)>0 and R_e divides step(n), e>w/2. e<=w since a width-(w+1) output starts1 and cannot equal the all-nine word of that width. Fold q modulo e; every column has at most two raw entries, so each cyclic rotation is a positive multiple of R_e with quotient 1..4. The resulting exact cyclic carries v_j satisfy Q_j=10v_j-v_(j-1). Since the raw tape is symmetric about w-1, evaluation at both 10 and 10^-1 yields 99 V(10^-1)=0 mod R_e. As in pinned README, the decimal carry word is period dividing gcd(e,2). The singleton central column (there is at least one because 2e>w) has raw value18 since K>0. With carries in 1..4, the only solution to 10v_j-v_(j-1)=18 is 2,2. Period two then forces all carries2 and all folded sums18. Therefore all singleton central columns are raw18. For h=w-e>0 the exterior complement relation forces q_(h-1)=18-q0<18, so K=2e-w. For h=0 all raw entries18, giving K=w. This proves the asserted unique candidate for an actual higher rank.

## Macroscopic stock regeneration gate
Any new centered-18 stock K'>=3 after K=0 must come from a centered raw-9 plateau of length at least K'-g in the previous actual source, with zero carry across that plateau. In fact for each output digit9, the exact possibilities (raw, incoming, outgoing) are (18,1,1), (8,1,0), (9,0,0). Thus the raw tape underlying a contiguous output-nine run has the form 18^a [8 optional] 9^b: carries never rise and can fall only once, on an 8. The previous-centered overlap of the new nine interval has length K'-g and is symmetric (for G it omits the last low-index-to-high-index cell of the interval). For length>=2, the only symmetric substrings of such a monotone tape are constant 18 or constant 9. A constant18 overlap contradicts K=0; hence it is constant9 with actual zero ports. This is an exact necessary interface for delayed renewal, not a guarantee that a raw9 plateau can itself be recreated.

## Application to strict trailing-zero exit
With the notation and true Y width from trailing-zero-exit.md, W0=2f+2 and K0=2(t-1), t>=2. During the entire uninterrupted stock epoch after Y, every candidate next-state high rank (e>current source width/2) is at most f+t. Any high-rank same-next alias of any physical width of a target in the epoch is at most f+t+1, regardless of factor loss. Actual width growth consumes finite stock and contact is forced within 10(t-1) clocks. This bounds the entire first stock epoch, not merely clocks 2 or 3. For renewal beyond this budget, a new macroscopic centered-18 stock must be produced from the raw9 plateau gate or the construction must enter a rank at/below half width. No claim that all future high ranks are excluded, and no assertion of all-time safety.

Example with true cap a=101001, f=6, b=a-reverse(a)=900, t=2. The genuine finite seed E=1000899999099 proceeds through Y=10910899979100, 11108899781001, 21127699661112, 42244399333224, 84477798677448. All six are nonpalindromic; centered stock sizes 3,2,2,2,2,0. This is only a concrete physical stock-exhaustion example, not a Lychrel witness.

## Verification
Executed companion JS: 41937 actual reverse-add transitions; 20496 positive-stock cases; 92 stock regenerations of length>=3 after zero stock; 1107 high-rank source divisibilities; 1163 high-rank next divisibilities; 159 strict-exit stock epochs. Zero failures. Regression includes arbitrary integers, random padded exterior caps, constructed multiples, and strict-exit arithmetic supersets. These are corroboration only. The first draft's stock counter returned -1 on an odd-width absent stock; corrected to max(0,...), reran all tests. Lean/lake absent; arithmetic layer supplied but uncompiled, no original-step semantic connection claimed for that file. Issue506 and recent public sources still open. Serotine registration rejected AGENT_LIMIT. No finite seed with all-time safety established.
