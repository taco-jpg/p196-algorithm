# Eventual-affine physical rays and 9/18 stock transfer (2027-01-02)

**OPEN.** No decimal Lychrel witness. Paper criterion and exact symbolic computations, NOT Lean kernel verification. Entry main commit observed 46fe015170e7c9e714906e0fd99dfd50c3385e8c. Read main README, docs/CURRENT_STATE.md, free-calendar-periodic-quotient-20261231, and free-calendar-affine-multirun-renewal-20270102. The current repository reports no accepted existence proof.

## Stronger constructive criterion: eventual affine chambers

A run (q,a,b) has length a+b*k, q in 0..18, b>=0; allow negative a if b>0. For each affine expression e(k)=a+b*k required to be strictly positive, with b>0, its exact sufficient nonnegative integer threshold is max(0,floor(-a/b)+1). For b=0 require a>0. All finite sequences of such constraints admit the maximum threshold K. Choose comparisons of two remaining lengths by the sign of the slope difference, then constant difference if slopes tie. Require the chosen signed difference to be positive beyond K. This replaces the earlier conservative same-sign comparison and allows genuine eventual alignment even when the comparison fails at k=0.

For each constant coefficient run, c -> floor((q+c)/10) on the binary carry set is idempotent. Emit the first digit separately, then the constant remaining digits with the stabilized carry; append the true overflow digit only if final carry is one. Positive last coefficient ensures canonical width. Reflect the entire normalized row, including this actual overflow, and zip by the eventual affine comparisons. Each nonempty overlap emits the sum of the corresponding mirrored digits. This is pointwise identical to original reverse-add coefficient arithmetic for every integer k>=K; it preserves the genuine center without padded high digits. A mismatching digit overlap certifies that the normalized integer is nonpalindromic throughout the same ray.

If a finite path of T>0 exact edges gives Q_T(k)=Q_0(k+1), with each phase nonpalindromic and positive total slope, then take seed N=normalize(Q_0(K)). The exact edge identities imply its ordinary iterates are the normalized phase rows at k=K,K+1,... by induction. Every phase has a genuine digit mismatch and K never decreases. This gives actual decimal existence if a return is found. An observed equal skeleton is only a candidate. On a repeated (q,b) skeleton, the intercept difference vector v may provide an entirely new ray direction: if v is componentwise nonnegative and nonzero, start at the old row evaluated at the accumulated threshold and set slopes to v; re-run the exact symbolic return checker. No return is inferred from finite samples.

## Executed search

Run node eventual.js (deterministic seed). 23,611 admitted initial symbolic rays out of 24,000 trials; 1,496,366 symbolic edges; 34,667 independent ordinary BigInt arithmetic, mismatch and center comparisons; maximum threshold 86. Four same-(q,b) skeleton repetitions, all with a negative center drift; no candidate with a nonnegative drift, no existence witness. 8,096 eventually palindromic rays, 12,735 run-limit stops, 2,780 horizon stops. Earlier 12,000-trial exploratory pass had 492,021 edges; the expanded pass initially failed an arithmetic control because its targeted generator could generate a zero outer coefficient when width was one. The generator was corrected, canonical positivity assertion added, and the final deterministic run completed. Only the corrected run is counted in run.json. Bounds and sampling prevent a global exclusion.

## Exact finite transfer, not a repeatable renewal

The discovered returning skeletons reduce to a particularly short actual transfer. In units-first coefficient notation define
    A(a,b) = 9^a 18^b 9^a
    B(a,b) = 10 9^a 8 18^b 8 9^a 10.
For a>=2, b>=2, ordinary normalization of A emits 9^a 8 9^(b-1) 0^a 1. Mirroring at full width gives A(a,b) -> B(a-1,b-1).

The following table is the exact twelve-clock trajectory of A(2,b) for every integer b>=20, without a parity restriction. Each row is H 18^(b-d) rev(H). The actual normalized digits have a mirror mismatch in every listed phase. Run node twelve.js to reproduce the symbolic table with b=20+k and threshold zero.

    t   H                     d
    0   9,9                   0
    1   10,9,8                1
    2   1,0,18,17             2
    3   2,1,17,16             2
    4   4,3,15,14             2
    5   8,7,11,10             2
    6   16,15,3,2             2
    7   7,13,9,5,11           3
    8   15,6,9,12,3           3
    9   6,12,16,2,6,12        4
    10  13,5,13,5,13,5        4
    11  4,9,9,9,9,9,14        5
    12  9,9,9,9,9,9,9         5

Thus A(2,b) ->^12 A(7,b-5), physically gaining five total coefficients while consuming five central 18s. The odd center, when present, is genuinely even coefficient 18. Critically this is NOT an invariant affine return: substituting a=7 in the actual next twelve clocks gives a different 23-run row, with exterior H = (8,17,7,12,13,9,9,5,6,11,1,10) and middle 18^(b-5) when the source is A(7,b), b>=20. (The two adjacent 9s appear as one run in the program.) Do not extrapolate the drift to arbitrary a. For the actual continuation of the first return this second formula applies when initial b>=25. This finite transfer is the meaningful structural finding of the repeated skeletons, not a Lychrel construction.

## Targeted relay searches

- node relay.js: both A and B cap types, fixed outer lengths 1..64, central length 20+2k, 180 clocks or run-limit 220. 128 initial rays, 580 independent arithmetic controls, 71 horizon and 57 run-limit stops. The only observed nontrivial return between these cap types beyond their universal one-clock A-to-B edge is the narrow a=2 / B(1,b) twelve-clock transfer above and its immediate continuation. No nondepleting return. This is not an all-width exclusion.
- node contact.js: both cap types, growing outer length 2+k, fixed central lengths 1..30, 240-clock horizon or run-limit 220. All 60 trajectories hit run limit, 906 physical controls, no original skeleton return or witness. Both-growing exact controls in that file show that making the outer stock grow initially does not preserve the narrow transfer. No proof excludes another contact architecture.

All data are reproduced by standalone JavaScript using ordinary decimal BigInt arithmetic in controls. No Lean or lake executable was available locally; no new kernel theorem is asserted. Serotine authenticated status did not confirm a vacant slot; no registration or agent interruption attempted. Next constructive task is to replace the narrow stock transfer by a composable multi-phase interface with an independent regenerator of central 18s, or synthesize returning affine chambers directly. The mathematical obstruction is depletion and shape change, not lack of a sufficiently large finite initial stock.
