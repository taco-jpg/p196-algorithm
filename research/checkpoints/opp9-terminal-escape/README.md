# Nonperiodic opposite-nine collars: exact terminal escape exclusion

2026-12-31. Scope: original decimal reverse-and-add. This is an all-time *exclusion for two specified exterior streams*, using the existing Lean front-speed theorems plus an independently replayed finite computation. It is NOT an existence proof, NOT a new kernel-checked theorem, and NOT an exclusion of arbitrary exterior streams.

## 1. Exact assumptions and reduction

Use the original `lean/P196/FoldedCarryTransducer/Definitions.lean` (Transition, emit, Terminal, terminalExtra, terminalCenter) and `lean/P196/MovingWall/NineWireCore.lean`. Consider an actual positive finite seed whose exterior indefinitely maintains a fixed ordinary pair index a with q_t(a)=9 and opposite exact port bits (E_t,1-E_t), and whose actual length growth is G_t. Thus the high digit at a is 9E_t. No hypothesis of periodicity of the inner coefficient word, collar, drift, stock lengths, or terminal parity is made. The clock and port stream are prescribed, including relative phase.

Let x(t) be the first non-nine ordinary coefficient after a, or the true half-width if none exists. All coefficients from a through x(t)-1 are nine, so the low carry and outward high carry propagate unchanged across them (at q=9 both recurrence maps are the identity on carry bits). The output coefficient at each such index strictly greater than a is nine under either F or G: A=9(1-E_t), B=9E_t, and in G the previous B is also 9E_t. By the assumed fixed exterior at a, x(t+1)>=x(t). This covers even arbitrarily oscillating nominal seams. At the cut x(t) the delayed high digit for G is exactly 9E_t. In particular the short terminal may contain zero ordinary pairs.

Put r(t)=floor(L(t)/2)-x(t), where L(t) is the genuine digit length, and encode the inner remainder as (phase t mod D, q[0..r-1], center c). The center is absent in even length, and otherwise c is the doubled digit in {0,2,...,18}. The first ordinary residual q, if present, is not nine and necessarily q<=8 for E=1 or q>=10 for E=0. No other initial restrictions are imposed.

The deterministic exact residual step is particularly simple: form the symmetric full inner coefficient word U=q ++ [c if present] ++ reverse(q). Normalize it in base ten from low to high with inlet E. Its final carry MUST equal 1-E. If not, this residual cannot occur with the stipulated exterior. If G=1 append the true high delay digit 9E to the resulting digit word, otherwise append nothing. Refold by summing opposed digits and doubling an odd center; remove the maximal leading run of nine ordinary pairs, increment phase. The resulting word is exactly the residual at x(t+1). This follows also directly by separating the low/high scans at the actual Terminal. No free high carry, invented center, or synthetic end is used.

Important general consequence: for ANY fixed periodic opposite-nine stream of this kind, the reduced residual is a deterministic partial dynamical system. If any infinite valid trajectory visits bounded residual widths infinitely often, it repeats a complete (phase, q, c) state and its subsequent residual is periodic. Hence a genuinely non-eventually-periodic residual must satisfy r(t)->infinity, not merely have unbounded limsup. In particular a bounded oscillating collar or a growing collar that repeatedly returns to bounded size is not a genuinely new nonperiodic escape from this reduction. This does NOT identify residual periodicity with a particular previously tested transfer graph or prove the complete exterior repeats.

## 2. Exact finite true-terminal check

Two independent arithmetic implementations in [opp9_terminal_check.cpp](opp9_terminal_check.cpp): folded two-pass low/high carry and Terminal formulas, and direct full symmetric coefficient normalization. Both enumerate *all* possible residuals with r<K, every phase and both parities, then follow the deterministic residual map (allowing the width to increase again, not artificially truncating it at K). Both executions terminate every candidate by a carry mismatch. They produced byte-identical complete histograms.

| stream | G | E | K | candidates | maximum successful transitions | all fail by transition |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| p11 | 00001110001 | 00111010011 | 5 | 7,884,481 | 27 | 28 |
| p12/P53 | 100010001000 | 100101011010 | 6 | 163,422,600 | 30 | 31 |

The count at residual width zero is D*11 (including the physically rejected even empty remainder). For r>=1 it is D*9*19^(r-1)*11, by the forced first coefficient and the 11 center possibilities. The checked per-width maximum successful transition counts are p11 (9,15,20,24,27), p12 (9,15,19,24,29,30). Maximal intermediate residual widths observed are 8 and 7, respectively; there is no fixed-width truncation. The 16 ordinary coefficient cells allocated in the code are safe independently of those observations: in 31 steps the stated clocks have at most 12 growths, and each two growths add at most one ordinary pair (plus a possible parity offset). The input width is at most five.

Reproduce using assertions enabled:
```sh
g++ -std=c++17 -O3 opp9_terminal_check.cpp -o /tmp/opp9
/tmp/opp9 > /tmp/folded.log
/tmp/opp9 --independent > /tmp/direct.log
diff -u /tmp/folded.log /tmp/direct.log
sha256sum opp9_terminal_check.cpp /tmp/folded.log /tmp/direct.log
```

Source SHA-256: 0713850354be204378b3f372135b45140de1b843a25e417d44bdcfb94c954a78. Both histogram files SHA-256: 76f8302dd86b072728a071850e25efbe5887d7ee3d404598194d8b3bc061347d. Source Git blob 09627dcc5fed1eb1de7ae5249738ae3b4dc4ed8b. The result is an exact exhaustive arithmetic computation, not a sampling of seeds or a new Lean check. Lean/lake unavailable in this execution environment.

## 3. All-time contradiction without periodic collar hypotheses

The repository's existing P11WireNoGo and P12WireNoGo have exact matching G,E and depths K=5,6, respectively. The P53 association is documented in [p53-p3-speed-obstruction](../p53-p3-speed-obstruction/README.md). Their certificates yield respectively 3T <= 11(x(T)-x(0))+50 and 13T <= 96(x(T)-x(0))+193 for a sustained ordinary front window. Their average minimum front speeds are 3/11 and 13/96, strictly above genuine half-width growth 2/11 and 1/8.

Assume the prescribed exterior persists at every time. If at any time r<K, Section 2 excludes all later continuation. Therefore r>=K at EVERY time; the front really exists and the entire K-pair window fits. At the front the actual low/high bits and previous nine meet all the hypotheses of SustainsNineWire, including front_mono and front_nines by the argument above. Restart at any positive age and any phase if necessary. Then apply the original `P11WireNoGo.no_sustained_wire` or `P12WireNoGo.no_sustained_wire`. Equivalently, the strict linear front-speed inequality contradicts x(T)<=floor((L(0)+clockSum(T))/2) for large T. This closes the previously left-open short terminal escape as well as every long collar: no fixed translation, temporal return or assumed collar growth rate is used.

This is a scoped all-time argument with a finite checked computational premise. A Lean proof still requires formalizing the residual stripping/terminal bridge and finite check (or a smaller symbolic certificate); no new kernel verification is claimed. The first supplied P29 block-transfer source has G=00001110001, but its exterior E must be matched separately to the p11 stream before claiming that the P29 cap is excluded by this result.

## 4. Constructive decision

Variable drift and independent inner stock delays cannot rescue either of these exact sustained Opp9 streams. A productive positive construction must change the actual exterior stream, break the persistent opposite-nine cut, or use a stream with a certified speed not exceeding its physical half-width growth. For a fixed stream with an unbounded genuinely nonperiodic terminal remainder, a viable protection proof must tolerate r(t)->infinity and cannot rely on recurring small residuals. This does not settle decimal Lychrel existence.
