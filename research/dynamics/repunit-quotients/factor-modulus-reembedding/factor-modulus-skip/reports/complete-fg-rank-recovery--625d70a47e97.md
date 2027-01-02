# Complete FG recoveries at first overlap, and a second noncanonical pump

Scope: nonzero-units positive antisymmetric skew E at literal first-overlap N=(10^p−1)(10^p+E+1), followed by **exactly** a flat then growing actual clock. Larger disjoint-minus folded recovery is classified by a complete finite two-ended graph. A new all-parameter noncanonical contact is exhibited. No infinite recurrence is claimed.

## Why only full anti ordinary output is possible

Use the original first-overlap notation and physical carry equations in first-overlap-one-clock-recovery.md. Let b be E's nonzero units, hence head10−b and doubled center c=2(b−1), with shifted anti interior q_i+q_(p−i)=18 for 1≤i≤p−1. The two-clocks F,G require b≤6 (if b≥7 the first flat head is at most7, and cannot grow on the second clock).

The resulting even width is2p+2. A disjoint rank p+k (k≥2) requires terminal raw18. The original flat output center c′=2((c+l_p) mod10) must be8 or18 for the second clock to emit center digit9 (requiring l′_p=1); only b=3,l_p=0 or b=5,l_p=1 can do so given b≤6.

For b=5,l_p=1, the first strict interior is reflected low, last strict high. The last intermediate raw is9 if a terminal nine run follows the strict high, or at most17 if the strict high is the last cell (exceptional first/last F sum17). A final raw18 would require intermediate last raw8 or18 to emit high9 with h′_p=1; raw8 cannot give l′_p=1, and raw18 is excluded. For b=3,l_p=0, first strict high and last strict low, hence head after F15 and after G6. Terminal18 requires intermediate last raw9 (h′_p=0,l′_p=1). Any terminal source nine run would have emitted18 under the first flat, not9, so last source strict low is at the terminal cell. Its intermediate low digit in G is0 (9+incoming1). Thus the preceding output pair is at most9. There is exactly one terminal18, so rank must p+2 and the preceding required anti partner of head6 would be12, impossible. All larger-rank FG recovery therefore has full ordinary anti row at rank p+1.

## Exact complete graph

The companion JS enumerates all 160 two-clock port values (l,h,L,H,d) with the exact F/G equations in noncanonical-fg-rank-recovery.md. It starts with true outer port(0,0,0,1,1). For each b=1…9 and possible actual head output y, it enforces the true source center c, intermediate center c′, and final even last raw18−y. There is no arbitrary closure of the right boundary.

Since E>0 and LSD b≠0, the outer signed coefficient is exactly 10−b (positive leading signed coefficient and signed low coefficient congruent b mod10). The graph also tracks both signed normalization borrows and the pending left digit, so every edge represents an actual antisymmetric signed skew, not merely arbitrary anti raw q. At each inward pair, source raw q and18−q advance the left physical port and backward right physical port, emitting y and18−y. The terminal checks close the actual signed center and all true physical ports, including the unpaired source ordinary cell when p is even.

Exact completed counts:

- 96 starting roots; 2716 reachable vertices, 4677 edges, 15 true terminal states.
- Reverse coaccessibility has 156 vertices, 4 roots, whose (b,first output) are (3,6), (5,1), (5,2) (the last occurs twice).
- The exact label-language check on every reachable coaccessible edge, with true terminal labels, gives precisely the following possible output forms (subject to source path acceptance):

```
b=3: [6,10] 9^(p−3) [8,12]
b=5: [1,0]  9^(p−3) [18,17]
b=5: [2,1,10] 9^(p−5) [8,17,16].
```

In particular the nonnine labels are confined to the indicated prefixes and their anti-reflected suffixes, not a finite sample of body lengths. Their next exact factor caps, with P=10^(p−2), are respectively 710P−6, 110P+99, and 221P−12.

## New b=3 all-parameter physical pump

For j=0 or1 and k≥0, let p=9+10j+20k, Q=10^p. Signed skew high-half coefficients are

```
[7,9] · [3,3,0,−7,−9,6,−3,0,7,9]^k · suffix_j
suffix0=[3,3]
suffix1=[3,3,0,−7,−9,6,−3].
```

Use central signed0 and negative reverse for the low half. Choose canonical actual cap D with upper digits max(δ,0), center0, and reflected lower digits max(−δ,0), so D−rev_p(D)=E. The source n=(D+1)(Q−1) is disjoint; it genuinely grows to literal first-overlap N. The exact signed-normalization and physical-port loop in the JS returns to the identical full state; both terminal phases close all carries and the true center. Hence the next actual clocks F,G yield the even row [6,10]9^(p−3)[8,12].

All source/intermediate rows are safe: D's mirrored outer digit sum7 precludes a palindrome n; N begins1 ends6; the flat head is15 (odd), and the later row has ordinary raw9 (odd). From this latter anti row the original next numeral is exactly

```
U=(10Q−1)(710P−6).
```

Indeed baseline symmetric sum is (10Q−1)(10Q+1), and the antisymmetric signed deviation is −3·10^p+10^(p−1)−10+3=−290P−7, giving the displayed cap. That cap D_new=710P−7≡1 mod9 is nonpalindromic in its disjoint minus factor.

The next disjoint cap Φ step is exactly D_new→1310P+86 (padded reversal 400P−93), so its first overlap skew is **310P+86**, units6. Its actual next local clocks are F,F,G, not the same-horizon FG recovery. No immediate recurrence follows.

The other two output caps have next first overlap skews 760P−67 and 724P+563 (units3; after successive flat cap clocks). Neither literal immediate F,G returns to an anti row: the second head-side raw is respectively12 and6, rather than the required10 for b3. Longer overlap contact remains open.

## Replay

Run the companion JS. It checks the complete graph, all coaccessible output labels, the exact full-state b3 pump and both terminal phases, and 26 parameter choices by original BigInt transitions. The finite certificates and true carry equations prove the all-parameter claims; the samples are independent diagnostics. No Lean claim or all-time conclusion.
