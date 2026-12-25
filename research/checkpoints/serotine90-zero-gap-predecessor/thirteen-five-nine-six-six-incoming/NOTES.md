# Incoming restrictions for the remaining r1=6 branch

Status: complete Lean source; native compilation 和 official verification are pending. The author source/mathematical review has32 checks, 和 the reproducible arithmetic record has95 checks. No theorem acceptance is claimed.

## Exact scope

Source `c6bed35e98979c60034d38771110cfea39fae566`, module
`P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineSixSixIncoming`,
imports only `ZeroGapThirteenFiveNineEarlierIncoming` (f243).

The endpoint `surviving_nine_ancestry_full_incoming_entry` retains the exact29 input arguments of f243:
five actual admissible rows s,r,h,q,a, their widths S,R,H,Q,A, all four nextWidth equations, all four complete SAME-row joins, q nongrowth, A≥5, 和 output a prefix13/5/9 with fourth9 or14. No ancestor, orbit membership, time bound or extra width is assumed.

A single application of f243 retains the complete14-field conclusion:
rNG/hG/qNG/aNG, R=H, A=Q=H+1, a3=9, q3=4, all required fourth low/reflected cuts, 和 the original entry structures. Its completed r1=1 branch is returned directly. The new work classifies its residual r1=6 branch.

## Four target cases

Write c_i=carry r i 和 d_i=carry r(R−i). In every r1=6 case,
r0=6, c1=c2=d1=d2=0.

| r prefix | (c3,c4) | (d3,d4) | Nongrowing incoming s prefix |
|---|---|---|---|
| 6,6,2,0 | 0,0 | 0,0 | 3,3,1,0 |
| 6,6,6,10 | 0,1 | 1,0 | 3,3,3,5 |
| 6,6,6,9 | 0,0 | 1,1 | 3,3,3,4 |
| 6,6,6,14 | 0,1 | 1,1 | 3,3,3,7 |

These are necessary correlated local cases, without a claim that every local case extends to an arbitrary complete row.

The actual r→h nongrowing emission at column1 forces h1=12. The retained h profile gives h2∈{4,13}. Its growing emission into the actual q3=4 forces h2=4,h3=0 or h2=13,h3∈{0,9}. Applying the actual r→h cells at columns2 和3 yields the table.

The proof retains the boundary R=4: symmetry would make r3=r0=6, excluded by every table row. Therefore R≥5. If s grows, R=S+1 then gives S≥4, justifying the fourth source-column equation.

## Incoming clocks

For a nongrowing s, S=R, all four first low cuts are0, 和 the first three reflected cuts are0. The fourth reflected cut is1 only for the target r3=9/source s3=4 case. These exact statements are in `SixSixNongrowthIncoming`.

A growing s cannot produce target prefix6/6/2/0. Output6 fixes s0=15 和 low1=1. The next output6 restricts s1 to0 or9. If the third output were2, the actual source coefficient s2 would be2 or11. Its delayed reflected digit at the next column is then positive, contradicting output0. Thus a growing incoming source requires r2=6.

The remaining growing source triples 和 cuts are:

| (s0,s1,s2) | low cuts1,2,3 | reflected cuts1,2 |
|---|---|---|
| 15,0,6 | 1,0,0 | 0,0 |
| 15,0,15 | 1,0,1 | 0,1 |
| 15,9,15 | 1,1,1 | 1,1 |

Writing e=carry s(S−3), the fourth actual cell gives
`s3 + 6 = r3 + 9*e` 和 `carry s4 = e`.
Therefore r3=9 gives s3=3 or12; r3=10 gives4 or13; r3=14 gives8 or17. The next reflected cut remains free beyond its inherited bit bound.

The proof uses bounded natural arithmetic 和 accepted general carry/emission identities. It does not turn the computational table into an unverified axiom. The saved local scalar calculation independently produces NG counts1/1/1/1 和 G counts0/12/12/12.

## Complete stronger control

The closed endpoint `physical_six_six_two_incoming_div11_control` contains83 full fields. The six physical rows are:

| Row | Width | Outgoing carry | Coefficients |
|---|---:|---:|---|
| s | 14 | 0 | 3,3,1,0,2,5,14,14,5,2,0,1,3,3 |
| r | 14 | 0 | 6,6,2,0,4,11,9,9,11,4,0,2,6,6 |
| h | 14 | 1 | 12,12,4,0,9,3,0,0,3,9,0,4,12,12 |
| q | 15 | 0 | 3,6,7,4,9,12,3,0,3,12,9,4,7,6,3 |
| a | 15 | 0 | 6,12,14,9,9,4,7,0,7,4,9,9,14,12,6 |
| b | 15 | 1 | 13,5,9,9,9,9,14,0,14,9,9,9,9,5,13 |

All five physical joins hold at every column. The complete canonical numerical chain is:

```text
22101377210011
→ 33102654520133
→ 66205200140266
→ 132409300390532
→ 367502304294763
→ 734994707500526
→ 1360000414999963
```

Every displayed value is a nonpalindrome, divisible by11 和 nondivisible by3. Mod3 residues are1,2,1,2,1,2,1. The source includes all seven canonical statements, all six reverse-add equalities, all six row values/moduli, the complete retained ancestry 和 the new s/r profiles.

This control preserves only the explicitly stated finite history. It supplies neither original196 membership nor the full F8/minimum-gap suffix geometry. A future proof using those additional premises is still open.

## Earlier actual calculations retained

The first width12 direct control is preserved at `86e6bd6c3984ab441624bb302938b3d6b780780b`; its first numeric successor is a palindrome. A direct width12 centre replacement by14 failed the intended fourth9 premise, giving a3=8/output17, 和 its chosen seed was10mod11. Both actual computations are preserved in the selected data.

The final width14 control inserts an additional symmetric central buffer 和 a pair14/14. This retains the required r/h/q/a prefixes while avoiding every palindrome in the displayed finite chain. There was no whole-target or orbit census.

## Files 和 review boundaries

- Full source: `c6bed35e98979c60034d38771110cfea39fae566`.
- Full29/0 API: `4ae5489112001b091fb0b2a5c3bbe219759a495c`.
- Full two-endpoint audit: `789ac0c8601696ad050f30a8d4b7ee6917761228`.
- Exact source/type/101-literal binding: `8a4aa2cb4091a7c44fe67548ce80c8278cb3f0bb`.
- Complete selected data/95 checks: `28025ad7d93ced54f3398c43e2a6ba9658104258`.
- Exact reproducer: `f0ad290d27ce6a15e2b696b100bef7d51af6b26e`.
- Closed-control source generator: `4d8c8de6c9f90622cfccc759b4681bed8ded9517`.
- Fresh bounded coordination evidence: `55b666721a772e4c2794dec3c1d4ae812b24a0cb`.

The sole direct parent f243 has independent40-check peer `34d6e7dc5722c21a581112170012f6dff54338a8` 和 reviewed index `e7eef4ae9a84c8c2a7837d59e54c70f2cd2d6caf`. Recursive prior sources are f243, fd2e,0ce9, accepted5d74 和 accepted Foundation8a. The direct f243 parent remains native pending. Original fd2e failed its first native build in run51846838076; the exact failure index is `f33a6fabd2d2fcce05bba23c8a0baa9bc7a311ee`. Original0ce9 has all seven compiled products from that run but has no official replay, endpoint acceptance or fresh accepted key. Root owns the dependency repair selection.

No frozen source, current native gate or repository ref was modified. No Lean/controller, accepted proof replay, provider log or artifact payload was run/acquired. Independent source/API peer was requested from current_gaps. The next native acceptance requires the exact parent objects 和 full current two-endpoint audits; this checkpoint creates no controller or activation.

## Private Std compatibility repair

The original source `1aae1b6c624eef8ecce83f9abf9272f3a0c36d40` is retained unchanged in original index `5a2663b68b41ab842b5133794c3c941acc8fb8f5`. Root identified one Std compatibility issue in private `six_six_width`: this environment does not provide the `by_contra` tactic. The repaired source `c6bed35e98979c60034d38771110cfea39fae566` replaces exactly one line by:

```lean
  apply Classical.byContradiction
  intro hsmall
```

The complete one-stage forward/inverse delta is `98ae6e43b89dea64204b393238e4ef54e2d530b9`. Its14 author checks preserve every other source byte, including both full29/0 theorem statements, both public proof bodies, all four local cases, all101 literal cells, the complete83-field control 和 every import/option/definition. The full audit remains `789ac0c8601696ad050f30a8d4b7ee6917761228`. The API changes only its source binding; the source-binding record changes only its source SHA, byte count 和 line count.

The existing95-check arithmetic record is reused unchanged; no arithmetic computation or Lean proof was rerun for this private tactic repair. Root reports an independent22-check mathematical reconstruction at code `fcd68ac902bc3dc9ec24b0f1bed6a2ccfb66aea9` / data `6d1079e07e498788e1fa18746d9d38012c7ecb58`. That reported computation is distinguished from native Lean acceptance. Root reviews this exact repaired source separately.

This repair creates source/checkpoint blobs only. It does not activate a controller, change a repository ref, accept a theorem or assert original196 membership.
