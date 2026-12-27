# From six correlated profiles to the actual 185→188 refinement

## Folded rows 和 the retained context

For canonical decimal digits \(d\) of width \(L\), indexed from the units position, write
\[
q_i=\operatorname{columnSum}(d,L,i)=d_i+d_{L-1-i},
\qquad c_0=0,\qquad
c_{i+1}=\left\lfloor\frac{q_i+c_i}{10}\right\rfloor.
\]
The normalized digit is \((q_i+c_i)\bmod10\). The folded coefficients are symmetric, bounded by 18, 和 even at a central self-reflection. Their carries are bits. “Low cuts” mean \(c_0,c_1,\ldots\); “reflected cuts” mean \(c_L,c_{L-1},\ldots\). Nongrowth means \(c_L=0\), so \(\operatorname{nextWidth}(q,L)=L\); otherwise the width is \(L+1\). The formulas are the existing Foundation definitions.[^foundation]

The actual theorem keeps its original 18 arguments, including the selected donor context 和 its correlated prefix hypotheses. Its retained result supplies canonical \(u\) at time \(t-22\), canonical \(z\) at \(t-23\), the full physical edge \(z\to u\), \(Z=U\), \(U\ge23\), 和 \(t\ge110\). Neither the late-time fact nor additional predecessor rows become new caller assumptions.

The previously supplied `FreeBitEarlierSevenCellProfile` is a disjunction of six correlated profiles. In coefficient order \(0,\ldots,6\), they are:[^profiles]

| Bits \((a,b)\) | Folded coefficients of \(u\) |
|---|---|
| \((0,0)\) | \([5,2,3,12,4,9,4]\) |
| \((0,0)\) | \([5,2,3,12,9,8,9]\) |
| \((0,0)\) | \([5,2,3,12,9,8,14]\) |
| \((1,0)\) | \([5,6,13,11,14,8,9]\) |
| \((1,0)\) | \([5,6,13,11,14,8,14]\) |
| \((1,1)\) | \([5,6,18,1,14,18,14]\) |

Each arm also specifies complete low 和 reflected carry lists. The argument uses that existing disjunction; it performs no new enumeration.

## The earlier elimination of \(a=1\)

The 185-term parent already proves \(a=b=0\). Its argument for \(a=0\) uses two frozen backward transports on the actual rows. The two \((1,0)\) arms give \(u\)'s initial four coefficients \([5,6,13,11]\), while the \((1,1)\) arm gives \([5,6,18,1]\). The corresponding predecessor prefixes are
\[
z:[2,13,6,5]\ \text{or}\ [2,13,8,10],
\qquad
r:[1,6,13,2]\ \text{or}\ [1,6,14,4].
\]
The alternatives remain correlated through both transports.[^fourth]

A genuine predecessor \(s\to r\) then contradicts the existing theorem
`one_six_high_third_forces_fourth_at_least_seven`: any admissible input of width at least 4 whose output begins \([1,6,13]\) or \([1,6,14]\) must produce a fourth folded coefficient at least 7. Here that coefficient is respectively 2 or 4. Thus \(a=1\) is impossible. The original six-arm disjunction then gives \(b=0\), because its sole \(b=1\) arm also requires \(a=1\). The earlier reasoning belongs to the frozen 185 parent; the 188 consumer reuses its conclusion.[^bits]

## The two remaining bad00 arms

Among the three \((0,0)\) profiles, the last two share the six-coefficient prefix
\[
u:[5,2,3,12,9,8].
\]
They differ at coefficient 6, so neither alternative is discarded prematurely. The first normalized full 9-argument incoming theorem, applied to the retained SAME \(z\to u\) edge, forces
\[
z:[2,11,1,6,4,14],\qquad Z=U.
\]
The second full 9-argument theorem, applied to the actual edge \(r\to z\), forces
\[
r:[1,5,10,12,11,16],\qquad R=Z.
\]
Both transports retain admissibility, exact width equations, full finite joins, 和 correlated cuts.[^sixtransports]

The final obstruction is the frozen Foundation-only sixth bound. For an admissible input of width at least 6, output prefix \([1,5,10,12,11]\) implies sixth output at most 15. Its full 10-argument corollary excludes sixth 16. Applying that corollary to the actual \(s\to r\) edge contradicts the displayed prefix of \(r\). No growth assumption is supplied to the bound.[^sixth]

## Why these are actual predecessors

The same canonical predecessor helper is copied literally from the existing source.[^predecessors] Positivity of the actual 196 orbit supplies canonical digits for the predecessor integer. Canonical width uniqueness 和 the representation theorem identify the resulting folded output with the already retained target row.

Inherited \(t\ge110\) justifies
\[
(t-24)+1=t-23,\qquad (t-25)+1=t-24.
\]
Consequently \(r\) represents the actual orbit at \(t-24\), 和 \(s\) represents it at \(t-25\). The joins hold at every index below the actual target width, not merely at the displayed prefix.

Room is derived as well. The nongrowing transports give \(R=Z=U\ge23\). Writing \(q^s=\operatorname{columnSum}(s,S)\), every step satisfies \(\operatorname{nextWidth}(q^s,S)\le S+1\). The actual equality \(\operatorname{nextWidth}(q^s,S)=R\) therefore gives \(S\ge22\), hence the required \(S\ge6\). The predecessor construction therefore introduces no extra caller premise.

## The surviving complete profile 和 status

The sole surviving arm yields
\[
\begin{aligned}
(q_0,\ldots,q_6)&=[5,2,3,12,4,9,4],\\
(c_0,\ldots,c_7)&=[0,0,0,0,1,0,0,0],\\
(c_U,c_{U-1},\ldots,c_{U-7})&=[0,0,0,1,0,0,0,1],
\end{aligned}
\qquad q=\operatorname{columnSum}(u,U).
\]
The first three outer result bundles remain literal. In the fourth, the same 16 witnesses 和 all 169 old facts remain; the three complete lists increase 185 ordered terms to 188. The result is a conditional refinement of the supplied original 18 context, not a global exclusion or an occurrence claim.[^result]

Status remains **source-only**. The frozen dependency graph still selects `Source35RetainedDonorFifth` source `85e756170d855889076d8d7137ebfc0e48f68d35`, which failed in native 302. No failure cause or object acceptance is inferred. A future gate needs an explicit reviewed dependency amendment.

## Frozen Lean references

[^foundation]: `P196.Foundations.LychrelDigitSums`, source `8a865176625283648a8a20dd2411ed77670eb0a2`; definitions `columnSum`, `carry`, `Admissible`, `Canonical`, `nextWidth`.

[^profiles]: `FreeBitEarlierSevenCellProfile`, source `06e14a58accf6654e54a5b02b28f4517b761e0b5`.

[^fourth]: `five_six_selected_fourth_nongrowing`, source `8e81ae330c4849c3a6623618e2087026f863fefb`; `two_thirteen_selected_fourth_nongrowing`, source `99c30db544ed06847957e4e47244fbfb1a8883ba`; `one_six_high_third_forces_fourth_at_least_seven`, source `673f66619f52acd35fedf116da3c52bd00d17335`.

[^bits]: `ZeroGapOriginal88OldestIncomingBitsZero.original88_retained_oldest_incoming_bits_zero`, source `536afceb0c9f9c6f2551b8084b217c74e6e27f07`, full 18-argument audit `39f7e5d17fe5147735391a85c92286492e64a19b`.

[^sixtransports]: `five_two_three_twelve_nine_eight_incoming_profile`, normalized source `885a898e14b1b7fcb0216c70e3da2270712c9441`, full 9-argument audit `ca1ecaa46d6d060ce5df688f0ce76f1740fce97a`; `two_eleven_one_six_four_fourteen_incoming_profile`, normalized source `b3dc800b43479836f22c9e1a799883470613d0b1`, full 9-argument audit `27a78e218a666aaa4998285c69a3cebdf6a6e822`.

[^sixth]: `one_five_ten_twelve_eleven_sixteen_false`, source `6d712fe9a494cf1abfe7fff765ea0a2f09a6e005`, combined 19-argument audit `fb3b900e905d634ca069bfc0bc3856efd1e5b170`.

[^predecessors]: `canonical_step_pair_predecessor`, literal donor source `9a4afcdee918bf435a4b7f03c88b5c27d1ff2167`; the helper uses Foundation canonical existence, representation 和 same-width pair-sum equality.

[^result]: `ZeroGapOriginal88OldestFirstZeroProfile.original88_retained_oldest_first_zero_profile`, source `2223b362e1f991ccdac5739ddadc6d3596aa68c7`, full 18-argument audit `79e959090ee01fabfb14409a3b62d0b4f73a77f0`; independent 470-check index `7fb74e1541597dcfbcf66d59fd63bc2e7724317c`. Both actual modules are under `P196.Actual196NongrowthAdjacency`.
