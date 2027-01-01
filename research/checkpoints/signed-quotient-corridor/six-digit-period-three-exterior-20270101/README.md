# Six-digit exterior obstruction to persistent nonconstant period-three signed quotient bulk

2027-01-01. Scope: mathematical derivation plus an exhaustive finite necessary-state graph, NOT a kernel-checked existence or nonexistence proof. Read d0c384a524a19522b45249c5908c39fd1d463bca, f89af39312eb4c2801cd29a2fcfd9a8fb1e198eb and current main README. No accepted decimal existence proof located. Instead of increasing a cap-length grid, retain *all possible* unknown interiors while imposing exact exterior observations.

## Exact exterior recovery at arbitrary width

N=11K has L digits, M=L-1, K padded to M. Fix depth k>=2 with L>=2k. Let P be the first k digits of N as an integer and Q the last k digits (with padding). Put D=10^k, r=reverse_k and let e be the true binary incoming carry into the highest k columns of N+reverse(N). Then

    F=P+r(Q)+e; g=[F>=D]
    P' = F if g=0, floor(F/10) if g=1
    Q' = (Q+r(P)) mod D.

This follows directly from column addition with the original width: the low k columns start with zero carry; the high k start with e. The full high window F includes the new leading digit if g=1. No assumption on the center or other digits is needed.

The padded high k-1 quotient digits are floor(P/11): indeed P=floor(N/10^(L-k)) and floor(floor(N/10^(L-k))/11)=floor(K/10^(L-k)). The low k quotient digits are Q*11^(-1) mod D (11 is coprime to D). The high output quotient window, keeping the old alignment, is floor(F/11). Thus its leading extra digit is b_M=floor(floor(F/11)/10^(k-1)), and its remaining k-1 digits are the virtual d_(M-1),...,d_(M-k+1). This works even if product growth is caused by crossing a product-width threshold without quotient-width growth: b_M then vanishes.

Let x_j=a_j, y_j=a_(M-1-j) for j=0,...,k-2, A_j the j-th product digit from the left, and D_j the j-th virtual output quotient digit from the left (ignoring b_M). Use initial x_-1=y_-1=0, low multiplication carry C=0, high multiplication carry H=0, low signed b=0 and high signed B=b_M. At each j compute in order:

    H <- A_j-y_(j-1)-y_j+10 H
    C <- floor((x_j+x_(j-1)+C)/10)
    b <- floor((x_j+y_j-9 H+b)/10)
    B <- D_j-x_j-y_j+9 C+10 B.

Then H=c_(M-j), C=c_(j+1), b=b_(j+1), B=b_(M-j-1). The first two identities are ordinary multiplication-by-11 carry equations, the third is the forward signed recurrence, and the fourth is the same signed recurrence solved backward at the high digit. Induction gives the exact compensation T_(j+1)=b+B for every j=0,...,k-2, including either parity and either width transition. This is stronger than merely choosing a head carry independently at every clock. It introduces no restrictions on cap lengths, gaps, or center.

## Necessary-state refinement

Use the complete settled nonconstant period-three bulk graph of f89af393 (recomputed from all 10^6 digit-pair words, enumerating all consistent cyclic binary multiplication and addition carries). An edge carries its genuine product growth bit g; the output phase is (X_i,Y_(i-g)). Every clock of an aligned, persistent, settled nonconstant period-three stock that satisfies the signed corridor maps to such an edge. Require that the bulk block denotes the same absolute folded-index residue classes from one clock to the next; equivalently there must be enough overlap of the settled source image and chosen next stock to justify this edge. The graph does not assume a fixed cap or center.

At depth one take the product with the actual leading and units digits and their exact one-column transition. Iteratively remove zero-indegree and zero-outdegree nodes, then compute SCCs. Retain only edges internal to SCCs containing an actual growth edge. An actual infinite orbit of positive integers is strictly increasing (reverse(N)>=1), hence width is unbounded and it has infinitely many growth clocks; any path in a finite graph eventually stays in an SCC, which must contain a growth edge. Thus this restriction is sound for the eventual suffix of every such hypothetical orbit.

For each retained depth k state append all ten inward leading digits and all ten inward trailing digits; enumerate both possible e. Use the exact exterior recovery above, rejecting negative T_i for i=1,...,k. Retain only edges projecting to the previous depth edge with the SAME growth bit and both exact projected exterior windows. The new source and target retain actual k+1 exterior digits, not independent cap choices. Repeat trim and SCC restriction. At every depth an eventual genuine trajectory would still appear in a growth SCC. For depth six, eventually L>=12 holds automatically. All actual finite centers are allowed, since the graph overapproximates the interior and never constrains the center. This is a necessary-state exclusion, not a sufficient global certificate.

## Executed result

Reproduction: g++ -O3 -std=c++17 exterior.cpp -o exterior && ./exterior

    literal audits 708269
    bulk core 3354
    growth head SCC 12 vertices 4674
    depth 2 lift vertices 467400 edges 524883 negative T cases 116382
    trim 7344 growth SCC 20 growth vertices 7119 projected phases 399 original SCCs 7
    depth 3 lift vertices 711900 edges 895737 negative T cases 186786
    trim 21666 growth SCC 12 growth vertices 11856 projected phases 213 original SCCs 5
    depth 4 lift vertices 1185600 edges 1328382 negative T cases 332634
    trim 18066 growth SCC 19 growth vertices 18066 projected phases 135 original SCCs 4
    depth 5 lift vertices 1806600 edges 1941984 negative T cases 486342
    trim 8184 growth SCC 100 growth vertices 4662 projected phases 135 original SCCs 4
    depth 6 lift vertices 466200 edges 424728 negative T cases 155382
    trim 0 growth SCC 0 growth vertices 0 projected phases 0 original SCCs 0
    stop resource bound

The final generic stop message is caused by an EMPTY graph (not an exceeded resource bound). Depths two through six completed. The independent direct integer audit used 100,000 randomly generated positive K, exact N+reverse(N), and full signed carry streams, testing all disjoint exterior depths available up to eight; 708269 depth-specific audits passed. The executed C++ file is blob d371691b1259ecf08758fe9be29181963a45b8d6, published at b36dbce3c4dd6db9f2f1c4745dce7e70a0b22772; fetched blob matches.

## Conclusion

No hypothetical all-time signed-quotient corridor orbit can have a persistent nonconstant settled period-three bulk with compatible aligned phase transitions at every sufficiently late clock. All 12 formerly surviving one-digit growth components are eliminated, without a bound on caps or centers. This strengthens the earlier bare-stock exclusion. It does not exclude transient period-three stocks, a collapse to constant or another period, a newly emitted non-overlapping stock, or any orbit outside this corridor. It does not prove palindrome occurrence. The depth-six boundary obstruction requires only the first five reflected signed sums, so a constructive period-three proposal must abandon at least one of the stated hypotheses. The general exterior recovery is reusable for other periods and mixed bodies.

Lean 4.19.0 executable not found locally. ExteriorArithmetic.lean.txt is a proposed elementary arithmetic formalization only, not a compiled or accepted endpoint; no proof of the finite graph computation in Lean is asserted. No all-time finite seed, no Work/Codex, no paid credits.
