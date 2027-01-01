# Exact classification of direct reciprocal first-overlap rank switches

This is an algebraic all-parameter result about a particular rank-transfer architecture, **not** a proof of a Lychrel number. Let (Q=10^p), and use ordinary, unpadded decimal reverse-add.

## 1. The two direct switches are unique at each shift

At a first positive minus overlap (N=(Q-1)(Q+E+1)), where (0 < E < Q) is the width-(p) skew (D-R_p(D)), the decimal word is
```
1 | (E-1)_p | (Q-1-E)_p .
```
A disjoint-plus alias of larger rank (p+s), (1 ≤  s ≤  p), of the same width (2p+1) has a palindromic raw prefix of length (a=p-s+1), terminal (0^{s-1}), and actual doubled center 0. Thus (E) must have units 1 (units 0 instead gives center 9). Writing its padded digits (e_i), the complete folded row is
```
q_0=9, q_i=9+e_{i-1}-e_{p-1-i};(1 ≤ i<p), c=0.
```
Hence (q_i+q_{p-i}=18), and palindrome prefix gives (q_i=q_{p-s-i}) there. Composition gives (q_{i+s}=18-q_i) wherever (0 ≤ i<p-s), including (q_s=9) when (s<p). The terminal zero run gives (q_1=…=q_{s-1}=18). For (s>1) the only possible row is therefore
```
p=2ms, q=([9]18^{s-1}[9]0^{s-1})^m, c=0.
```
Indeed (q_{p-s}=q_0=9) forces (s divides p), and the final zero block forces (p/s) even. This also excludes the degenerate (s=p>1) by the reflected tail contradiction. For (s=1) the row is all nine with center0; the next numeral is palindromic (all raw carries zero), so is not a safe switch.

Dually at positive plus overlap (N=(Q+1)(Q+E)=1|(E+1)_p|E_p), a larger disjoint-minus alias needs center18, hence units of (E) equal 8. Its raw row has (q_0=9), (q_i=e_{i-1}+e_{p-1-i}=q_{p-i}), (c=18). The required anti-palindromic prefix and tail18 give the identical shift-complement law, now with the final high block. For (s>1) necessarily
```
p=(2m+1)s, q=([9]18^{s-1}[9]0^{s-1})^m[9]18^{s-1}, c=18.
```
The (m=0) case is not excluded by the raw reflection identity; numerical realizability of a particular disjoint representative must still be checked. For (s=1) the row is all nine with center18. These are necessary raw classifications, exhaustive for arbitrary payloads; their corresponding realizable finite bridges for the nondegenerate parameters were constructed in reciprocal-cross-sign-rank-skips.md.

## 2. Minus source signed skews have an exact block gauge

For the minus case (s>1), let (M=p/s=2m) and (B=10^s). The forced raw row implies that the first (s-1) digits of each block of (E) are all9 on even blocks, all0 on odd blocks. The block-end digits (x_j) satisfy (x_j=x_{M-2-j}) for (0 ≤ j<M-1), and (x_{M-1}=1).

Write the signed coefficients of (E=D-R_p D) as (d_i=D_i-D_{p-1-i}), with the unique actual borrow bits (b_i), (b_0=b_p=0), so (e_i=d_i−b_{i+1}+10b_i). At pair depth (i) set (L=b_{p-i}, H=b_i, L'=b_{p-1-i}, H'=b_{i+1}). Antisymmetry (d_i+d_{p-1-i}=0) gives the exact equation
```
e_i+e_{p-1-i}=10(H+L')−H'−L .
```
The outer pair (9,1) uniquely forces next ((L',H')=(1,0)). Inside a block the pair sum9 keeps either opposite state ((1,0)) or ((0,1)). At an even/high block end, sum (x) allows:
- Opp10: (x=9) retains Opp10; (x=8) moves to11 and the next first digit pair moves to Opp01.
- Opp01: only (x=9), retaining Opp01.
At an odd/low block end, sum (x+9) allows:
- Opp10: only (x=0), retaining Opp10.
- Opp01: (x=0) retains Opp01; (x=1) moves to00 and the next first digit pair moves to Opp10.

These four cases follow simply by substituting binary (L',H') in the displayed equation. The argument can stop at the actual center cut of the (p)-digit skew, which demands (L'=H'); the opposite half is fixed by antisymmetry. Using (d_i=e_i+b_{i+1}-10b_i), it follows that **every signed coefficient block is constant**, with value (+9) or 0 at even blocks and (-9) or 0 at odd blocks. In particular every adjacent high/low block pair contains at least one active (nonzero) block: the gauge cannot switch from inactive high (Opp01) to inactive low (Opp10) at the high end. Reflection and the center-cut equality handle the middle pair as well (if the cut lies between high and low, it forces a switch at the last high end, hence both adjacent blocks active).

## 3. Mod11 obstruction in a canonical minus cap orbit

For a disjoint-minus numeral (n=(Q-1)(D+1)), while (D<Q), the actual quotient update is
```
Φ(D)=10^{ℓ}+D-R_ℓ D,; ℓ=len(D).
```
If (D ≡ -1 mod 11), then (Φ(D) ≡ -1 mod 11): for even (ℓ), the formula modulo11 is (1+2D), and for odd (ℓ) it is (-1). In particular this applies to every canonical incoming minus cap
```
C_m=11(B^{2m-1}+1)/(B+1), D_m=C_m-1, p=2ms.
```
At its first crossing the source (D) has width (p) (each step grows width at most one), and (E=D-R_pD ≡  -2 mod 11). If the direct larger disjoint-plus switch has even increment (s'), Section 2 with (s') makes every signed coefficient block of even length uniform. Such a block contributes 0 modulo11. Thus **no even-increment direct minus-to-plus switch can occur from this cap orbit**, irrespective of rank or payload. For odd increment (s'), each active block contributes 2 modulo11: use (B'=10^{s'} ≡ -1), with (M') even, so ((B'-1)(+B'^{M'-1-j})=2) for active even (j), and the same for active odd (j) with negative sign. In particular the total number of active blocks is 10 modulo11.

## 4. No eventual uninterrupted fixed-shift reciprocal ladder

Fix (s≥2). The proposed reciprocal ladder has canonical minus inputs (D_m) above, with successive visits incrementing (m) by exactly one. For even (s), the previous obstruction rules it out directly.

For odd (s), there is a uniform bound on the time to first crossing: inside any fixed width (ℓ), two successive cap inputs cannot both have last digit9, because the last digit changes by minus the nonzero leading digit modulo10. Each input whose last digit is at most8 gives (Φ(D)-D=10^ℓ-R_ℓ D>10^{ℓ-1}). At most 18 same-width transitions then suffice to leave the width. Initial length is (p−2s+2), so the first crossing takes at most (18(2s-1)) clocks, independent of (m).

The literal starting decimal middle is a power of a fixed (2s)-digit block: padded base-(B) blocks of (D_m) are ([10,B-11]^{m-1}[10]) (strip leading zero digits of the first 10). A fixed finite number of cap updates preserves a common repeated word of length (2s) in the middle for all sufficiently large consecutive (m), with common finite end caps. This follows inductively: align the two words (D) and (R(D)) over their common periodic middle; one block of a fixed signed subtraction maps the incoming borrow bit monotonically to the outgoing bit. Iterating a monotone self-map of two bits reaches its fixed point after at most one block. Thereafter each additional middle block emits the same word, while only a bounded number of blocks at the ends is consumed by alignment, transient and fixed carry. Adding (10^ℓ) affects the fixed leading cap. Width cannot shrink because (Φ(D)>D), and whether it grows is decided by the common leading cap. The same bounded proof therefore applies through first crossing, with the clock of crossing identical for sufficiently large consecutive (m) because the initial rank gap is identical. The corresponding signed differences (D_i-D_{p-1-i}) also have a common repeated middle of period (2s).

Suppose both (m) and (m+1) sufficiently large had direct reciprocal switches with shift exactly (s). Insert the extra repeated period inside the common middle at an (s)-block boundary (consecutive periods are identical, so this is just a choice of split). By Section 2 its two signed blocks contain one or two active blocks, the others being zero. This alters (E mod 11) by 2 or 4, whereas both must be (-2 mod 11). Contradiction. Consequently the exact fixed-shift canonical reciprocal ladder cannot run forever. This does not exclude delayed, non-disjoint, or variable-shift switches, nor prove universal termination.

No Lean proof is claimed. All steps are integer/digit identities plus a finite carry pumping argument, not a fixed horizon simulation.
