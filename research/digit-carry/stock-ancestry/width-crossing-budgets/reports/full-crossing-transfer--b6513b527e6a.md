# Exact whole-word transfer count for GF^jG

This note extends the weighted bounded-root criterion in README.md. It is an exact finite-state counting construction for actual decimal arithmetic, with independent small-width integer comparisons; not a Lean kernel proof and not a bounded-root witness.

## State and transitions

Fix a finite actual clock calendar g_0,...,g_(T-1) in {0,1}; for the next width crossing from a genuine growth arrival use (1,0^j,1), 0<=j<=4. For an initial L=2m+epsilon digit input, peel exactly m exterior pairs at **every** phase, leaving epsilon plus the number of preceding growths actual digits in the middle. For the two-growth calendar the largest middle has at most three digits.

A column state records, for every phase t:

- A_t: incoming low carry at the current outer pair, initially zero;
- B_t: outgoing high carry at that pair, initially g_t;
- H_t: delayed high output digit, initially 1 on G and 0 on F;
- one nonpalindrome flag for each of the T+1 actual words.

Choose a raw digit pair (a,b), with b>=1 on the first column. The same pair can be grouped by q=a+b and whether a=b, because the step output depends on q and not on the orientation. Its split multiplicity is precisely the formula in README.md. At each phase, for the current input pair sum q, compute

    l=(q+A_t) mod 10,  A'_t=floor((q+A_t)/10).
    choose b' in {0,1} with floor((q+b')/10)=B_t.
    r=(q+b') mod 10,  B'_t=b'.

Emit (l,r) on F and (l,H_t) on G. On G set H'_t=r. On F set H'_t=0. This emitted pair becomes the next phase's input pair. The first high digit must be nonzero, and the appropriate phase's flag is set when the emitted pair is unequal. Continue the finite transition through all T phases at a column.

At the actual end of the m columns, initialize the true remaining middle word to empty (even input) or a single digit d in 0,...,9 (odd input). At phase t add that middle word to its reflected middle word, starting with the recorded A_t. The carry out must equal B_t. If the phase grows, append the delayed digit H_t to the high end of the middle result. This gives precisely the next phase's actual middle word, including the new pair or singleton at the physical center. For each phase require either the exterior flag or that the actual middle word is unequal to its reversal.

In particular the terminal checks do not permit phantom center digits, unmatched carry ports, or safety only at macro boundaries. No carry guess has been treated as evidence: on any accepted input, the low-to-high carry equations over the entire physical word, starting from zero, determine all carry bits uniquely. Therefore each actual accepted raw input is counted exactly once. Conversely every actual safe trajectory with that calendar yields one accepting path by supplying its real carries and digits.

## Rational counting identity

Let u_j be the finite vector of weighted states after the first pair, M_j the fixed matrix of subsequent pair transitions for (1,0^j,1), and v_(j,epsilon) the column of exact terminal-middle acceptance multiplicities. All entries are nonnegative integers. For m>=1,

    C_(2m+epsilon,j) = u_j M_j^(m-1) v_(j,epsilon).

Consequently the exact ordinary generating function for the two-growth safe raw input count, as a function of m at fixed parity, is

    C_epsilon(z) = z sum_{j=0}^4 u_j (I-z M_j)^(-1) v_(j,epsilon).

The five calendars are disjoint and exhaust the possible first crossings from an arrival by the verified width-growth bound. For the split-fiber measure p_(L+1) of README.md, the exact total incoming mass at the next width (unrestricted target set A_(L+2)) is

    B_(L+2) = (sum_j C_(L,j))/D_L.

This is a full-word rational weighted count before division by the explicit denominator D_L. It supplies the total-incoming term in the deficit/chi-square criterion. It is not the distinct-target image count and cannot by itself establish a deficit budget: coalescing raw inputs may produce the same target, and the target distribution may differ greatly. The cylinder loss in README.md proves that the unconditioned weights fail even if total incoming mass is large.

To count the chi-square collision term for factorized target weights, synchronize two copies of this finite relation on their emitted final numeral (paired stream and actual terminal middle word), and incorporate the reciprocal of the unnormalized target local weight on that final stream. This construction needs a specific supported weight family and an exact series estimate to be an existence certificate.

## Reproduction

The accompanying full_crossing_transfer.py implements the transition and terminal vectors by sparse dynamic programming rather than enumerating integers at the larger widths. It was compared with direct integer reverse-and-add for all five calendars at L=2,3,4,5, giving 20 exact agreements. The additional exact DP counts are:

| L | j=0 | j=1 | j=2 | j=3 | j=4 | total |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 8 | 0 | 0 | 0 | 8 |
| 3 | 45 | 74 | 0 | 0 | 0 | 119 |
| 4 | 485 | 794 | 644 | 204 | 0 | 2127 |
| 5 | 5300 | 9558 | 5494 | 2124 | 90 | 22566 |
| 6 | 53380 | 111412 | 94558 | 46522 | 7452 | 313324 |
| 8 | 5386560 | 12028552 | 11846220 | 6710632 | 1255952 | 37227916 |
| 10 | 539143150 | 1279158388 | 1348947332 | 804927668 | 177045282 | 4149221820 |

The additional wider sweep was terminated by the execution budget. No asymptotic estimate was inferred from these values.

The remaining exact target is to synthesize correlated regular weights for which the actual full-word incoming deficits satisfy the cumulative bound at arbitrarily large widths. This transfer implementation supplies a counting model for that target, not the missing weight family. Original decimal existence remains unresolved.
