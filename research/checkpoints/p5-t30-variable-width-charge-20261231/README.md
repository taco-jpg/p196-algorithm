# T30 period-five centered body: variable-width charge, temporal sieve, complementary stocks

2026-12-31 Pacific. PAPER + independently executed exact finite body computation, NOT Lean-kernel-verified. No positive decimal Lychrel seed is claimed. The original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence definitions are unchanged. This checkpoint does not search the exterior-port graph owned by native #967. It treats the narrower model of a primitive raw spatial period five extending through the true center, allowing a bounded moving exterior. It does not purport to reproduce the user's separate 62344-state census.

## 1. Original physical body and arbitrary-width matching

Index the symmetric raw coefficient row Q from the least-significant end. Q_i is the sum of the two physical mirrored digits (the middle coefficient is twice the middle digit). Length L is the genuine decimal width; Q_0>0. In a nonconstant periodic raw body W of period p, an incoming low carry is determined by the nearest non-nine to its left, and the high carry by the nearest non-nine to its right. Let x_i=(W_i+l_i) mod 10 and y_i=(W_i+h_(i+1)) mod 10. The two periodic carry scans close exactly. The original cyclic body update is W'_i=x_i+y_(i-g), where g=0,1 is the actual physical overflow. Thus 1=growth in the given calendar. At the actual head, l=0, h=g, and delay=1 when g=1. At each cut, the complete port is (l,h) for F and (l,h,delay) for G; the latter delay is the normalized high digit from the preceding physical column. At a true centered raw body of width M, W_i=W_(M-1-i mod p); when M is odd, W_(floor(M/2) mod p) is even. These are the physical equations in lean/P196/FoldedCarryTransducer/Definitions.lean, not a replacement dynamics.

A complete repeated tile with the same entering and leaving full port can be inserted arbitrarily many times without altering the finite boundary Walk. All emitted coefficients remain those of the periodic successor, the actual width grows by precisely g, and the true terminal is unchanged except for the original terminalExtra/terminalCenter. For multiple periodic stocks, this argument applies separately at each cut, with the finite collars scanned in their real order. This is an all-width local matching fact, not finite simulation. A genuine cyclic sequence of such finite boundary Walks with nonnegative stock increments and a true nonpalindrome witness every clock would give an induction on macro laps. No such complete boundary sequence is supplied here.

For a bounded nonuniform cap, take the periodic word in absolute head-index coordinates, not coordinates relative to a moving cut. For sufficiently large L, the inner periodic region has a full untouched period more than p cells from either boundary. The true carry scans fix its next periodic word uniquely, regardless of cap movement. Reflection about the true midpoint requires W_i=W_(L-1-i mod p); the odd center coefficient is even. Consequently the finite ring recurrence below also applies to the absolute body of any eventually bounded-cap path retaining a primitive centered raw period-five region.

## 2. Exact moving-cut charge and signed carry defect

Write Q=C ++ W[0:M] ++ reverse(C), d=length(C), M=L-2d, M=p k+r (0<=r<p), where W is indexed at the actual cut. Set A=sum(W), E=2 sum(C)+sum(W[0:r]), S=sum(Q)=2 digitSum(n). Then S=k A+E, including both physical halves and the true center. From ordinary reverse-add S'=2S mod 9. From the two periodic carry scans A'=2A mod 9. For arbitrary cut movement d'−d and actual clock g,

M'=M+g-2(d'-d),
E'=2E-(k'-k)A' (mod 9).

This follows by substitution and works for negative tile-count changes as well. It labels each physical cap by a residue independent of the unbounded width counter. At any exact profile return after T clocks, if A and E return and the body gains Delta k tiles,

(2^T-1) E = Delta k A (mod 9),
(2^T-1) A = 0 (mod 9).

In particular a unit A mod 9 forces T divisible by 6 and Delta k divisible by 9.

There is also an integer identity, not merely a residue. Let K be the actual number of nonzero carries in normalizing the entire raw row, INCLUDING the outgoing growth carry, and kappa the sum of both outgoing carry bits over one periodic tile. Directly summing the original column arithmetic gives S'=2S-18K and A'=2A-9 kappa. Set Z=pS-LA and H=2pK-L kappa. Exactly,

Z'=2Z-9H-g A'.

For bounded caps Z is uniformly bounded. Hence every infinite such path must satisfy the convergent signed balance

Z_t = sum_(j>=0) (9 H_(t+j)+g_(t+j) A_(t+j+1))/2^(j+1).

For an exact profile return after T clocks (Z returns since pS-LA is independent of added complete tiles),

(2^T-1) Z_t = sum_(j=0)^(T-1) 2^(T-1-j) (9H_(t+j)+g_(t+j)A_(t+j+1)).

This imposes an exact carry-flux condition before accepting any purported stationary or variable-width boundary cycle. H is independent of adding full symmetric tiles with matching ports: each added pair of p-coefficient tiles contributes kappa actual carries, so 2p Delta K−Delta L kappa=0.

Modulo 11, after any even actual width all subsequent n are divisible by 11 (digit reversal changes sign at even width and preserves it at odd width). At odd L the symmetric raw row therefore has zero alternating sum. With Alt(V)=sum_i (-1)^i V_i the cap label must satisfy

2 Alt(C)+(-1)^d Alt(W[0:M]) = 0 (mod 11).

Alt(W[0:M]) depends only on M mod 2p. This is the physical true-center constraint, not a congruence from an artificial center. The mod9 and mod11 labels and the signed integer defect are simultaneous necessary conditions.

## 3. Exact T30 arithmetic sieve, no joint exterior graph

Calendar 101010010010101010101010100100 has 30 clocks, 13 growth. A return of L mod 10 requires a multiple of ten calendar laps. At 300 clocks L increases 130, the centered raw body adds 26 tiles if the cap returns. Since 2^300=1 mod9, a 300-clock returning cap requires A=0 mod9. More generally apply the exact congruence to the actual recurrent body period.

Independent vectorized and scalar implementations enumerated the raw centered primitive p5 states (m,W), m=L mod10. There are 52200: 5*(19^3-19)+5*(19^2*10-10), enforcing the true odd-center coefficient. 48220 admit all 30 local clocks without leaving this model. The deterministic 30-clock partial map has exactly 18 cycles. The table gives (calendar laps, A mod9, extra multiplier required for a returning cap), cycle count, and min/max number of phases per body lap where the body alone fails to supply the original global Bad exclusion witness.

| laps | A | multiplier | cycles | missing-witness min/max |
| ---: | ---: | ---: | ---: | :--- |
| 10 | 2 | 9 | 2 | 20/20 |
| 10 | 4 | 9 | 3 | 30/40 |
| 10 | 5 | 9 | 3 | 30/70 |
| 10 | 7 | 9 | 2 | 30/60 |
| 20 | 2 | 9 | 2 | 55/55 |
| 20 | 7 | 9 | 2 | 60/60 |
| 30 | 0 | 1 | 2 | 100/100 |
| 30 | 3 | 1 | 1 | 160/160 |
| 30 | 6 | 1 | 1 | 100/100 |

The witness conditions are the existing original no-overflow/overflow palindrome characterization in lean/P196/Foundations/LychrelDigitSums.lean: on actual F at least one raw coefficient >=10, on actual G at least one raw coefficient outside {0,11}. Every body cycle in this narrower model needs an exterior witness at some phase. This is NOT an exclusion of a matching exterior. For F missing phases the body is entirely <=9, nonconstant, and both periodic carries are zero. A matching fixed cap must contain an internal high coefficient and end with low carry zero; its first and last coefficients cannot be high, so cap width at least 3, and at least 4 if the first coefficient is 9. These are only necessary restrictions.

Any return of a bounded exterior with identical profile in this model needs at least 900 original clocks: the 10-lap body cycles require at least 2700, the 20-lap ones 5400, the 30-lap ones 900. This remains valid for an eventually bounded moving cap when two full profiles repeat, by the absolute-coordinate observation and the charge identity. It is not an all-calendar exclusion or an assertion about a separate terminal collar model.

9000 independent literal-integer one-step controls on the recurrent body phases verified actual growth, synchronized interior and true center. A single physical head coefficient 12 or 4 forces growth or flat respectively. This validation checks local arithmetic, not full exterior matching or infinite survival.

## 4. Constructive pivot: complementary two-stock phase with exact nondepleting charge allocation

Take m=9 and W=(1,9,9,1,18), A=38 (2 mod9), a genuine centered primitive body. Under the given calendar, its raw cyclic body at successive 30-clock boundaries is:
```
m  W
9  1 9 9 1 18
2  9 9 1 18 1
5  9 1 18 1 9
8  1 18 1 9 9
1  18 1 9 9 1
4  1 9 9 1 18
7  9 9 1 18 1
0  9 1 18 1 9
3  1 18 1 9 9
6  18 1 9 9 1
9  1 9 9 1 18
```
The complement V=18-W=(17,9,9,17,0), mass 52, commutes with both cyclic F and G: incoming carries complement, because 18-q+(1-l)=19-(q+l), so normalized digits are 9-x and 9-y. This verifies all 300 phases algebraically by the same cyclic map. Nonconstant W remains primitive throughout this exact cycle.

Put V as an outer periodic stock on both physical halves and W as the inner stock through the true center. Keeping finite boundary collars and local phase aligned, let the outer stock increase by u complete tiles on EACH physical half, the inner centered raw stock by v tiles in total. Actual 300-clock growth 130 gives 10u+5v=130. Mod9 requires 2u(90-A)+vA=0 mod9. For the unit A this is u=2 mod9. Choose u=2, v=22. Both stocks increase, all length changes are integral, and true-center parity and tile phase return. Indeed for every phase of the complementary pair, the exact raw mass difference between successive macro parameters is

4(90-A_t)+22 A_t=360+18A_t,

so the actual digit-sum difference is 180+9A_t (zero mod9). Each stock is lengthened by an even number of odd-length tiles, so all physical alternating mod11 charges are unchanged. The exact carry-budget difference, if the complete physical seam/caps are supplied, is

Delta K=(2(360+18A_t)-(360+18A_(t+1)))/18=20+9 kappa_t.

This is exactly 4 complementary-period carry counts plus 22 ordinary-period carry counts, since symmetry gives kappa_t=2 times the forward-period count. Hence the arithmetic budget agrees with all-width physical carry normalization, not merely a residue test.

The pair also supplies the original global nonpalindrome witness at EVERY clock: on F, one of a non-nine coefficient and its complement is >=10; on G, a coefficient and its complement cannot both be in {0,11}. Thus the body pair resolves the single-body nonpalindrome deficit without using an exterior safety witness. This is a concrete nondepleting charge-compatible candidate, NOT a closed family.

The remaining strict port seam is substantive. At the 20 solo missing F phases the inner body is low (both carries 0) and the complementary outer body is high (both carries 1). Direct strict same-port gluing is impossible there. A finite guard must reset the forward carry to 0 and backward carry to 1; one raw coefficient cannot do both (forward input 1 demands q<=8, backward input 0 demands q>=10). A two-cell guard such as [18,0] realizes those F ports for one clock; it emits [17,1], and future seam closure is not established. No independent selection of guards at successive clocks is permitted. This is the exact next constructive gate: a regenerating collar plus physical head over the 300 original clocks with stock increments (u,v)=(2,22), or a nonuniform multi-lap closure. The modulus-nine obstruction alone no longer forces 2700 clocks for this two-stock arrangement.

## 5. Reproducible scalar check

Run the adjacent replay.py. The computed recurrence is finite in body phase only; no finite survival of a seed is promoted to proof. Lean 4.19 was unavailable locally, so no new formal theorem is described as compiled or kernel-verified.
