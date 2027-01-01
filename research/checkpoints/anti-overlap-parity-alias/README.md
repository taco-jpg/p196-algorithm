# Anti-overlap parity-changing alias macros

Exact finite carry-loop construction for folded rows (outermost raw pair sum first; center is twice the middle digit, or absent on even numerals). This is a genuine four-clock FGFG transformation, not an infinite-orbit construction.

Write (B_N=[8,10,1],9^N,[17,8]), center 2.

| Parameter | Source folded row | Center |
|---|---|---|
| (N=2r+1) | [8,18,7](11,7)^r[11,0] | 2 |
| (N=2r+1) | [8,18,7](11,7)^r[11,4] | 12 |
| (N=2r+4) | [8,18,7,11,0,11](7,11)^r[3,3] | 4 |
| (N=2r+4) | [8,18,7,11,0,11](7,11)^r[3,7] | 14 |

All hold for integer r≥0. For odd N the intermediate rows are [17,16,16](2,16)^r[2,1 or 10], center4, and [8,15,14]9^N[3,5], even. For even N they are [17,16,16,2,2,2](16,2)^r[7,6 or 15], center8, and [8,15,14,9,4,4]9^(N−3)[13,14], even. Both then reach [17,11]9^(N+1)[7,10], even, and B_N.

Replay: `python3 parity_alias.py`. Exact source Git blob `283dbe6a205a32a63682e514cb88746206ac6c91`. Independently replayed by project controller: all four kinds, r=0..4, 80 exact integer reverse-add steps, true centers, no palindrome, and closed full-port loops. The encoded cut port is 20·l+10·h+pending on growth (pending omitted otherwise); loops through the four stages have ports (10,26,20,29) for odd N and (20,13,10,29) for even N. The proof uses r=3 with an interior tile and r=4 showing that exactly that tile is inserted at every stage. Closed deterministic carry-loop insertion preserves both incoming and outgoing carry and pending digit, so it proves every r≥3 by induction; r=0,1,2 are separately checked. This is an exact arithmetic finite-loop certificate, not a Lean kernel theorem.

The even-N sources are alternate non-anti ancestors; the transformation is not a direct continuation from B_N. No safe regenerative return or bounded-root genealogy is established. No Lychrel existence claim.
