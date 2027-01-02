# Constant-count elastic corridor factor exchange

All s≥3; X=10^s, M=X−1. Let B be the literal decimal binary palindrome whose base-X blocks are (11100)^12 111 (each 1 denotes (X−1)/9). P=10^s·9B is a positive Pal9 trailing-zero source, actual width 64s. Algebraically P=X(X³−1)R13(X⁵), with R13(Y)=1+Y+…+Y^12. The root therefore also has the larger literal M_(3s) factor. The phrase rank doubling below refers to the chosen retained factor M_s in the later corridor, not an increase of the maximum factor rank over the component.

## Exact original seven clocks

The block certificate is low-first prefix, repeated middle 12 times, suffix, and cap:

|row|prefix|middle|suffix|cap|
|---|---|---|---|---|
|p0|0,M|M,M,0,0,M|M,M|none|
|p1|M,X−2|M,0,1,M,X−2|M,0|1|
|p2|0,X−11|M,M,10,0,X−11|M,M|10|
|p3|X−99,X−12|M,98,11,X−99,X−12|M,98|11|
|p4|X−88,X−23|M,87,22,X−88,X−23|M,87|22|
|p5|X−66,X−45|M,65,44,X−66,X−45|M,65|44|
|p6|X−22,X−89|M,21,88,X−22,X−89|M,21|88|
|p7|66,X−176|M,X−67,175,66,X−176|M,X−67|175|

Each transition is exact original decimal reverse-and-add, with the cap's actual d decimal positions aligning reflected blocks. The width changes are G,G,F,F,F,F,G. The low two-digit residues of p0..p7 are 0,99,0,1,12,34,78,66. Comparing to twice each preceding residue proves nonpal at each source; p7 reverse ends71. The shared next integer begins8 and ends7 by the same outer cap175 and low66 as the earlier mixed-corridor packet, hence also nonpal.

## Fixed-count elastic gauge

Unlike the preceding O(X) corridor-count construction, this source has q9 strips. Write k=64, physical length ks+3. Every X-block is split into its low three-digit cap and upper r=s−3 stock. The stock is all zero or all nine; r=0 is also legitimate. For a low position i=bs+o the reflected position is ks+2−i. If o≤2 the paired block is k−b, offset2−o; if o≥3 the paired block is k−b−1, offset s+2−o. The following changes preserve every genuine folded pair and compensate exactly in literal addition.

- Swap upper stock (all offsets3..s−1) with its reflection in even blocks b=10,20 (0→9) and odd blocks b=3,13 (9→0).
- In low block offsets o=0, change the digit by −5 for b=4,14,24; by −6 for b=10,20,30; by −1 for b=8,18,28. In b=4 at o=2 additionally +2.
- At o=0, add +5 for b=1,11,21,31 and +6 for b=3,13,23.
- Reflect all changes with opposite sign. Every digit remains 0..9. These updates do not touch the leading cap175 or the units66.

The exact modular correction in base10 cyclic width2s has anti coefficients [−38,0,38,36^(s−3),38,0,−38,−36^(s−3)]. Its value modulo X²−1 is 242(X−1): the correction polynomial evaluates to (1−X)(3762+4(X−1000))=(X−1)(238−4X), whose difference from 242(X−1) is −4(X²−1). The original p7 has residue −242(X−1) because each paired five-block motif contributes 3(X²−1); thus the repick is divisible by X²−1.

The Lean proof independently uses even/odd block sums: after the repick the even-position sum including leading cap is 23X−16; the odd-position sum is 16X−23. So the literal repick evaluates modulo X²−1 to 23X−16+X(16X−23)=16(X²−1). It uses the exact original shell_same adapter with 3-digit cap slots and r-digit stock slots, not a synthetic folded state or a multiplication edge.

## Actual quotient

The new numeric representative equals (X²−1)Q(X), where the fixed signed polynomial of degree62 has these low-first coefficients (maximum absolute coefficient2035):

```
-66,171,-66,-769,-436,-835,-260,-835,-193,-1011,747,-841,747,-1781,577,-1847,753,-1847,820,-2023,1760,-1853,1760,-1793,1589,-1859,1765,-1859,1832,-2035,1772,-1864,1772,-1298,996,-1364,1072,-1364,1138,-1540,572,-764,572,-1198,-203,-1264,-127,-1264,-61,-1440,373,-665,373,-1099,-402,-1165,-326,-1165,-260,-1341,176,-566,176
```

This explicit fixed-degree quotient is checked by the independent literal verifier for every tested s and formally proven in `ElasticCorridorMorphology.lean` as `quotient_polynomial` (Int polynomial identity for every s≥3, original num). The same supplemental module proves `elastic_common_next_safe`, guarding the literal common successor. Exact immutable blob ea6631d0a4f93689742bcf4c710e6ae1ede332eb independently strict + official kernel PASS, both only propext and Quot.sound. Its degree and coefficients do not grow with X; this is the key improvement over the earlier huge corridor-count ramp.

## Scope and verification

Original Lean source immutable e72f565a3c0d7342dc34c563a68a5ce60d709cc5, strict local Lean4.19 and independent official lean4checker replay passed all six printed endpoints using only propext and Quot.sound. The original path, same-step equality, modulo M_(2s), physical width gain+3 and SafeComponent.Connected are formal, with true Full widths and nonpal original sources/repick. The shared successor nonpal is independently formalized in the supplemental morphology module using the analytic outer bound described above. Independent Node checker `verify_elastic_corridor.js` passes s=3..40, 38 cases,523640 literal digits including exact original trajectory and both repick and shared-next safety and Q polynomial.

No all-time safe orbit established. In particular a direct selected stock-length timer P_t=10^t M_(3s)R13(X⁵), t→t+2, cannot use macro FGFGF from p7: protected outer head sequence is 7→15→6→13→4→8 rather than 7→15→6→12→3→7. This is a specific failure, not a general obstruction. The new degree62 quotient still lacks an actual reciprocal component role; rank divisibility alone is not recurrence.
