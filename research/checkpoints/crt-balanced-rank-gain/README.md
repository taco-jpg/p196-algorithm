# Exact CRT gain of balanced decimal factor rank and mass

This is a constructive **four-clock bridge**, not an all-time recurrence. All operations below are the original integer reverse-and-add, with the usual removal of leading zeroes in reversal. No synthetic clock or center is imposed. The companion Node checker was independently replayed on 30 examples. The general argument below does not rely on extrapolating those examples.

## Statement

For odd coprime integers (3≤ A<B) and odd (r≥1), put (L=2ABr), (T=Br). There is a positive (L)-digit seed (n_0) such that the sum of its digits in every residue class modulo (Ar) is (9B). For (n_{t+1}=n_t+rev10(n_t)), every digit-residue sum modulo (T) of each of (n_1,n_2,n_3,n_4) is (9(2A-1)). Their true widths are (L,L+1,L+2,L+3), respectively, and all five numbers are nonpalindromic. In particular the source factor (10^{Ar}-1) gives way to the larger factor (10^T-1), with balanced mass (B→ 2A-1). The total balanced weight gain is ((2A-1)/A). The word has fewer complete new-rank blocks, so these facts alone do not permit iteration.

## Construction of the source

Index the (2AB) blocks of length (r) from the units end, and let (rho(i)=2AB-1-i), (s=AB-(B-1)/2). Baseline block digits are 4 in the lower half and 5 in the upper. Let the positive *raw-pair* blocks be the reflection-closed central interval ([s,s+B-2]) of (B-1) blocks. The negative raw-pair blocks will also be a reflection-closed collection of (B-1) blocks, with exactly the same residue multiset modulo both (A) and (B).

First force the negative pair ((s-2,s+B)). It has the same modulo-(B) reflection class as the positive pair containing (s). Its modulo-(A) reflection class occurs among the positive pairs: the central interval contains at least (A) consecutive residues (and the fixed reflection residue, if used, has even multiplicity by reflection symmetry). Remove one instance of that corresponding modulo-(A) class. The other positive reflection pairs have distinct modulo-(B) classes and none uses the unique fixed residue ((B-1)/2). For each of these pairs assign any remaining modulo-(A) class from the multiset. CRT gives a representative in ([0,AB)) having the desired two residues. Choose it or its translate by (AB) outside the central interval; the reflected representative is also outside it. Orient the modulo-(A) pair away from (0) and (A-1) when necessary to avoid the two endpoints (this is possible since these are paired). The excluded fixed modulo-(B) residue ensures that neither the next carry block (s+B-1) nor its reflection is a negative block. Distinct modulo-(B) classes ensure no collision between pairs.

Match the positive and negative pairs by their modulo-(A) reflection classes. For each positive pair increase one member's digit by one, and decrease the member of its matched negative pair at the same modulo-(A) residue by one. Replicate the resulting digits (r) times. All actual digits lie in 3..6 and the endpoints are unchanged. Their modulo-(Ar) sums are still (9B); the raw pair sums (at every full-width digit position) are 10 on the positive blocks, 8 on the negative blocks, and 9 otherwise. In every residue modulo (T) these raw sums total (18A). The source is a genuine positive integer of width (L).

## Exact physical carry ledger

Let (a=sr), (b=a+T), and index digit positions from zero at the units end. Use positive carry indices: position (i) emits carry (c_{i+1}∈{0,1}), with (c_0=0). If (d_i) are actual digits and the current width is (w), the next digit is
[
d'_i=d_i+d_{w-1-i}+c_i-10c_{i+1},; 
c_{i+1}=≤ft\lfloor(d_i+d_{w-1-i}+c_i)/10).
]
A final carry is the new leading digit; it is included in subsequent reflections.

For this constructed source, the complete sets of indices with carry 1 are:

| clock | current width | carry indices |
|---|---:|---|
| 0 | (L) | ([a+1,b]) |
| 1 | (L) | ([1,a] ∪ [b+1,L]) |
| 2 | (L+1) | ([2,a-r] ∪ {a+1} ∪ [b-r+1,b] ∪ [b+2,L+1]) |
| 3, (r≥3) | (L+2) | ({1} ∪ [3,a] ∪ [b+1,L] ∪ {L+2}) |
| 3, (r=1) | (L+2) | ({1} ∪ [3,a+1] ∪ [b+2,L] ∪ {L+2}) |

Intervals are closed. Here is an explicit verification of the carry table, including the true width shifts. Let E_i be the negative-block indicator, and note L=a+b-r. All digit strings below are listed in units-first order; an empty interval contributes no digits. E_i=E_(L-1-i), E=1 on [a-2r,a-r-1] and [b,b+r-1], E=0 on [a-r,a-1], [b-r,b-1], and the two end blocks.

At clock 0 the positive raw interval [a,b-r-1] starts a carry; the following raw-nine interval [b-r,b-1] propagates it, and q_b=8 kills it. This proves the first row. The resulting width-L digits d1 are:

| indices | d1 |
|---|---:|
| 0..a-1 | 9-E_i |
| a | 0 |
| a+1..b-r-1 | 1 |
| b-r..b-1 | 0 |
| b | 9 |
| b+1..L-1 | 9-E_i |

Reflecting at L-1, the raw pair sums q1 through index a-r-1 are at least 16 (at a-r-1 specifically 17); from a-r to a-1 they are 9; at a they are 1; inside the positive interval they are at most 2. By reflection the right edge has the corresponding reversed threshold bands. Thus the carry set of clock 1 is exactly [1,a] ∪ [b+1,L].

Its width-(L+1) output d2 is:

| indices | d2 |
|---|---:|
| 0 | 8 |
| 1..a-r-2 | 9-2E_i |
| a-r-1 | 8 |
| a-r..a-1 | 0 |
| a..b-r-2 | 2 |
| b-r-1 | 1 |
| b-r..b-1 | 9 |
| b | 7 |
| b+1..L-1 | 9-2E_i |
| L | 1 |

Reflecting this time at L, the raw sum q2 is 9 at index 0, at least 14 from 1 through a-r-1, 7 at a-r, 9 from a-r+1 through a-1, 11 at a, and at most 4 inside the central interval. The corresponding reflected bands have the same sums. Therefore clock 2 has exactly the indicated carry set. Its output d3, of width L+2, has the following digits (where interval bounds are as above):

| indices | d3 |
|---|---:|
| 0 | 9 |
| 1 | 8-2E_1 |
| 2..a-r-2 | 9-2(E_i+E_(i-1)) |
| a-r-1 | 8-2E_(b+1) |
| a-r | 8 |
| a-r+1..a-1 | 9 |
| a | 1 |
| a+1..b-r-2 | 4 |
| b-r-1 | 3 |
| b-r | 1 |
| b-r+1..b-1 | 0 |
| b | 8 |
| b+1 | 7-2E_(b+1) |
| b+2..L-1 | 9-2(E_i+E_(i-1)) |
| L | 0 |
| L+1 | 1 |

In the last repeated exterior formula, the endpoint E terms remain zero as appropriate. Every digit in the two exterior interior ranges is at least 5 without requiring any restriction on adjacency of negative blocks. Reflect now at L+1. At index 0 the raw sum is 10, at index 1 at most 8, and from index 2 through a-r at least 10 (at a-r the partner is b+1). For r≥3, index a-r+1 has raw sum 17 and the remaining indices up to a-1 have sum 9, propagating the carry. Index a has sum 1, and the central raw band is at most 8. For r=1, index a instead has raw sum 9 and index a+1 has sum 5, so the carry clears one column later. Reflection gives the right bands and last two raw sums ≤8,10. This proves the last carry set in each case directly. All carry values are actual decimal carries, and uniqueness follows from starting with zero units carry. This verification uses neither a fixed-width proxy nor any artificial terminal rule.

The source endpoints sum 9. Consequently the first clock is F, and the remaining clocks GGG. In particular, no unphysical fixed-width reversal is used after the first growth.

## Balanced residue sums and safety

For a width (w) word with residue sum vector (S_j), the successor vector modulo rank (T) is exactly
[
S'_j=S_j+S_{(w-1-j) mod  T}+H_j-10H_{j+1},
]
where (H_j=sum_{i≡ j mod  T}c_i) counts carry positions including the final carry index (w). This includes the extra leading digit automatically. The first carry set has length (T), hence (H≡1); the source raw-pair sums are (18A) in every residue. The resulting (S'_j=9(2A-1)). The second carry set is the complement of the first in ([1,L]), so (H≡2A-1). In row 2, shift the intervals starting at (b-r+1) and (b+2) by (-T); their union with the remaining indices is precisely ([2,L-T+1]). In row 3, shift the second long interval by (-T) and replace the residue of (L+2) by 2: the resulting multiset is ([1,L-T]), in both cases of (r). Thus each of these carry vectors again has uniform value (2A-1), preserving the uniform digit sums.

For even width and odd rank, reflection has one fixed residue class. If all residue sums are odd then the word cannot be palindromic, since the digits in its fixed residue class occur in distinct equal mirrored pairs and have even sum for a palindrome. This proves safety of (n_0,n_1,n_3). The physical leading and units digits of (n_2) are 1 and 8, those of (n_4) are 1 and 0; both are nonpalindromic.

A uniform digit-residue vector of value (9m) gives divisibility by (10^T-1), since its weighted sum reduces to (9m(1+10+...+10^{T-1})=m(10^T-1)). This verifies the actual factor claims.

**Scope.** The endpoint has larger rank and larger total balanced weight, but it is not known to belong to a source class allowing this same rank gain again. Indeed the natural sparse paired correction fails to restore the necessary carry-residue conditions. No all-time safety or decimal Lychrel existence follows. This is a mathematical argument with independent exact numeric checker, not a Lean kernel-certified theorem.
