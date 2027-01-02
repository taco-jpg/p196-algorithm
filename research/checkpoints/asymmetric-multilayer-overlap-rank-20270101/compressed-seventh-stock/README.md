# Polynomial stock compression for the all-rank independent seventh-clock construction

2027-01-02. Independent audit and resource improvement of the verified companion paper in main 9fd29098d0a9075504205859bc0dcf23761fd388. This changes the placement multiplicities, not the original decimal operation, local charge table, rank condition, or actual seven-clock calendar. It does not provide temporal regeneration.

## 1. Audit of the original CRT and physical words

Write Q=10^m−1, g=gcd(Q,99), R=Q/g, m≥3. The original paper's P713 is the product of the full 7- and 13-primary factors of Q. These primes are coprime to g, so P713 divides R, and Qprime=Q/P713 and Rprime=R/P713 are coprime to P713. The original paired multiplicity k0=(R−1)/2 is an integer (R odd). At phases p=−2 and s=−3, the mirrored weights d0=2·10^(−2), a0=2·10^(−3) satisfy d0=10 a0 modulo Q, so each D/H pair cancels all old rows and X. The resulting Z=k0 d0 obeys 1+100Z≡R≡0 mod R.

The exact scalar T0=1−910Z uses the prior true-center C/c charge +1, not a globally neutral T baseline. Its seam identity 10(T0+1)+91(1+100Z)=111 is valid. For the primary modulo Rprime solve, coefficient −1010100 a0 P713 has gcd with Rprime dividing 111=3·37, because 1010100=100·3·7·13·37, a0 is a unit mod odd Q, and the 7/13 factors were removed. Thus the gcd divides the modular residue T0+1. The primary multiple λ0 of P713 preserves the P713 residue. The secondary AB control b0=−990(1−10^(−5)) is a unit modulo P713 since 10^6=1 mod7 and13, hence b0=8910 mod each prime; neither prime divides 8910. The H-control coefficient −11100a0 is likewise a unit. Thus the two secondary equations for α0,β0 multiples of Qprime solve T1+1 mod P713 and the old-row constraint mod Q. Their effect is zero mod Rprime. All four chosen original multiplicities k0,λ0,α0,β0 are nonnegative and have exactly the asserted weighted residues. The prime-power argument does not assume squarefree Q.

The original table's equal-length controls were checked independently: in the low orientation, AA→D changes u0 by110, X by671, T by−1010; H→BB changes by−1100,−6710,+1000; AAA→BB by10010,+61061,−110110; AB→BA by−990,−6039,+10890. In the reflected high orientation the first three have equal changes, while AB→BA has opposite changes. The factor ratios for u0/u1/u2/u3 and X agree exactly. Guards A/B adjacent to slots preserve all boundary bits, including the T contribution. A leading low C and final low C give the proper actual center C/c seam with δ=1. The signed carry telescope for any low tile word joins because each signed tile returns to the same start state; each last short coefficient is0, so the short reflected word has actual odd center0. The long source formed by pair splitting has leading1, units0; the short has leading6, units5; both are positive nonpalindromes, exact widths W and W−1. Their common target is the literal M0. No assumption of earlier ancestry or retained rank in the two predecessors is used.

The original all-rank theorem therefore stands, but its requirement N≥Q of repeated baseline blocks is exponential. The following modular representation removes that resource bottleneck.

## 2. Bounded nonnegative cyclic phase representations

Work in ordinary integer residues mod Q. A negative exponent of10 means the inverse unit (equivalently replace the exponent by its least nonnegative residue mod m). Define cyclic symmetric weights and antisymmetric weights
  w_r=10^r+10^(−r),
  v_p=10^p−10^(−p−5).

The elementary exact modular identities are
  10w_r−w_(r+1)=99·10^(−r−1),
  v_(p+1)−10v_p=99·10^(−p−6).
They hold merely by expanding the two terms; no digit carry model is substituted for the integer congruence.

### Symmetric scalar representation

For any nonnegative integer K, choose c0=K mod g, so 0≤c0≤g−1≤98. Since 2K−2c0 is divisible by g=gcd(Q,99), solve 99N≡2K−2c0 mod Q with 0≤N<Q/g<10^m. Write its padded base-ten digits n_i∈[0,9], 0≤i<m. For each digit n_i add 10n_i to the coefficient of w_(−i−1) and −n_i to the coefficient of w_(−i). Add c0 at phase0. Their weighted sum is congruent to 2K=K w0. Because both phase maps are permutations of the m cyclic indices, each signed coefficient has exactly one term of the form10n_i and one of the form−n_i, plus the possible c0. All lie in [−9,188]. Add9 to every phase coefficient (or add0 if they are already nonnegative). Since
  9 Σ_r w_r=18 Σ_r 10^r=2Q mod Q,
the shift is neutral. The nonnegative result c_r satisfies 0≤c_r≤197, and Σ c_r w_r≡K w0. In particular total stock ≤197m.

### Antisymmetric scalar representation

For any nonnegative α, choose c0=α mod g. Solve 99N≡(α−c0)v0 mod Q, which is possible since g|(α−c0). Expand the least nonnegative N<Q/g in m decimal digits. For each n_i add +n_i to the coefficient of v_(−i−5) and −10n_i to that of v_(−i−6); add c0 to phase0. The weighted sum is congruent to αv0 by the second identity. Each coefficient has one term of each type and an optional c0, hence is in [−90,107]. Add a common offset90 (or any sufficient nonnegative offset at most90), using Σ_p v_p=0 mod Q because p↦−p−5 is a permutation. The result a_p is nonnegative and at most197. The use of +90 here, not +9, is essential.

These results are all-m elementary constructive coefficient representations. They exploit signed decimal basis differences and then positive neutral offsets; they do not ask a physical digit block to have a negative multiplicity.

## 3. Preserve the exact original CRT residues with bounded phase coefficients

Represent each of k0, λ0, β0 by the symmetric representation, obtaining coefficient families K_r, Λ_r, B_r, each in [0,197]. Represent α0 by the antisymmetric one, obtaining A_p in [0,197].

For a D slot at start p=r−2 mod m, its required reflected partner starts −p−4; hence its weight is d_r=10^(−2)w_r. An H or AAA slot at p=r−3 has weight a_r=10^(−3)w_r. Thus d_r=10a_r for every phase, not just phase0. An AB slot at p has asymmetric reflected sign and hence old-row weight b_p=−990v_p. At each phase r use:

* K_r AA→D slots and K_r paired H→BB slots at the respective shifted starts. Old row and X cancellations hold per phase, so Z'=ΣK_r d_r≡k0 d0=Z0 mod Q, T contribution −910Z'.
* 10Λ_r AAA→BB slots and 91Λ_r separate H→BB slots, all at start r−3. The old row/X cancellation again holds per phase and seventh charge contribution is −1010100 ΣΛ_r a_r≡−1010100 λ0 a0 mod Q.
* B_r separate H→BB slots at r−3 and A_p AB→BA slots at p. Their aggregate H weight is ΣB_r a_r≡β0 a0, and aggregate old-row AB weight is ΣA_p b_p≡α0 b0. Thus the exact old cancellation and seventh-charge change are identical modulo Q to those in the original CRT solve, even though individual replacements occupy different phases.

All old row congruences, Z', T, and the true-center correction remain exactly the original ones. In particular R|(1+100Z') and R|(T+1). Since Q|M0,M1,M4 and Q|X, the original six-clock identity yields Q|M6; and its exact M7=11M6−99(T+1) yields Q|M7. The rest M2,M3,M5 are the unchanged congruences. No new physical carry or temporal assumption enters the modular solve.

## 4. Exact physical polynomial allocation

Use the following baseline low block, with each displayed label a separate disjoint contiguous slot:

  C B [AA:d] B [H:pairedH] B [AAA:a] B [H:h] B [AB:ab] B [H:crtH] B C.

Its length is68 (tile lengths C7,A2,B3,D4,H6). Pad only **before the last C** with a word of A/B to length L≡1 mod m. The needed pad residue r0=(1−68) mod m is in [0,m−1]; use it unchanged except replace1 by1+m. This is zero or at least2 and thus expressible as 2x+3y (y=0 or1). It is at most m+1, so L≤m+69. Every slot retains a non-C neighbor on each side; padding after the final B cannot change any slot.

Repeat this baseline low block N times, where N=m·9·ceil(Cmax/9) and Cmax is at least1 and the maximum of every demanded per-phase count (K_r,10Λ_r,91Λ_r,B_r,A_p). Uniformly Cmax≤91·197=17927, so N/m≤17928. Because gcd(L,m)=1, for each of the six labeled slot positions its start phase in successive full blocks runs uniformly through every residue exactly N/m times. At each label/residue choose the first demanded number of distinct copies, which is ≤N/m. Match d/pairedH with their shifted phases, a/h with their shifted phase, ab at p, crtH at shifted phase. All labeled positions are disjoint even in the same copy. Equal-length substitutions and mandatory reflected counterparts leave h=N L and W=2h, phase arithmetic and the true C/c center unchanged.

Baseline neutrality is exact: for any fixed local position in each block, its positional weights in all N copies sum modulo Q to (N/m)Σ_{i=0}^{m−1}10^i. Since N/m is a multiple of9, this is a multiple of Q. This argument applies independently to every original u0/u1/u2/u3/X/T oriented tile contribution, and to the reflected block order because −jL also visits every phase uniformly. The local T charge baseline is therefore zero, **but the actual complete T baseline is 1** from its one true-center correction +10^h, where h divisible m. Repeated low C→C joins are permitted by the prior exact charge table; they are not true-center C→c joins. No boundary correction is lost.

Thus both literal signed predecessors and all eight states exist with the original safety and width calendar FFFGFGF, retained Q, and actual physical width
   W = 2NL ≤ 35856 m(m+69).
This removes the exponential Q-block lower stock requirement of the earlier particular CRT layout. Width is O(m²), not a claim of an optimal bound or of source-size independence. The actual number of D/H/AAA/AB changed slots is O(m), but the guarded neutral baseline still costs O(m²).

## 5. Exact independent diagnostics and current scope

The standalone `compressed_seventh_check.js` (blob 3b3514cbf269532d3824366b87721f1174645e86) recomputes the original CRT plan, constructs the bounded phase coefficients and physical layout, checks all represented target residues and old/new charge constraints, and performs actual string digit reversal/addition for both unequal-width predecessors and M0,...,M7. The three named literal tests all passed:

| m | N | baseline length L | true W | old uncompressed W where materialized |
|---:|---:|---:|---:|---:|
|3|108|70|15120|155844|
|4|1836|73|268056|1679832|
|6|594|73|86724|not materialized in the original checker|

Each original pair has widths W,W−1 and a common literal M0; all eight states are nonpalindromic, divisible by Q, and true widths W,W,W,W,W+1,W+1,W+2,W+2 with final endpoints9/8. Rank6 uses genuine nonzero secondary CRT values α0=681318, β0=340659, compressed to bounded phase counts and completely materialized (not merely modular diagnostics). The actual diagnostic uses a smaller sufficient common shift/ceil when allowed, retaining the universal bound.

`CompressedSeventhStock.lean` exact detached blob 722a479666f5ed72149ad6e4140b29f64fa0bf8e contains the local symbolic monomial and coefficient bounds, neutral shifts, aggregate lift, padding and width arithmetic. It is a source-only draft (normal executor offline/reset); final strict Lean4.19 and official kernel check pending. The full modular construction, physical allocation and original-decimal adapter are the paper proof above, not a new imported semantic Lean theorem.

There is no temporal return, new D-stock production by actual clocks, or all-time Lychrel certificate. This is a genuine polynomial-resource improvement of a fixed finite seven-clock construction and an independent audit of its original CRT/physical constraints. It does not duplicate the carry lane's M7 next-growth work.
