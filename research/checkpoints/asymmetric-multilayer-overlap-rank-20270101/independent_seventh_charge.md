# Independent seventh-clock charge control for every retained rank

2027-01-02. New exact finite construction in the five-tile geometry of the existing author's `compensated_rank.md`, `compensation_stock_cost.md`, and `seventh_clock_charge.md` (read immutable main 7a27737ad3e854234cd9b1d02498b10e3b9ca42b). It overcomes the paired-only seventh-clock obstruction, not the all-time or temporal renewal problem. All original reverse-and-add definitions remain unchanged. The local Lean algebra is separate from the physical paper proof and CRT slot construction.

## 1. Full seventh-clock charge and the true center

Use the original signed loops C,A,B,D,H, their true physical common target M0, actual orbit M0,...,M7, W=2h the true width of M0, E=10^W, and literal palindrome X of width W with M4=X+E−1, M5=11X. The low half is a word U over C,A,B,D,H starting in C; the high half concatenates the reversed tiles and uses orientation c for C. Both original unequal-width signed predecessors exist for every such word, by their exact telescoping carry equation and short zero center (cross_width_rank.md and compensated_rank.md). Define Z and Hsum to be the sums of 10^p over D and H occurrences respectively in the full oriented physical word, and C_L,C_H to be the analogous sums over C and c. The previous six-clock identity is

    10000 M6 = −28746149 M0 +17758239 M1 −889890 M4
               +989879 E −890879 +9900000 Z.

The previous seventh-clock identity is M7=11 M6−99(10B+1), where B is the literal reflected carry tape of M5→M6 without its last outgoing extra-column carry (which is one). Set T=10B. Let δ=[U ends in C]. The full charge T is a linear tile sum with exactly one true-center correction δ10^h:

| Orientation | u0 | u1 | x | t (local contribution to T) |
|---|---:|---:|---:|---:|
| C | 1089121 | 2069342 | 5900248 | 100 |
| c | 1220890 | 2440691 | 8420095 | 10099999 |
| A | 11 | 22 | 77 | 110 |
| B | 121 | 242 | 838 | 1000 |
| D | 1221 | 2442 | 8448 | 10100 |
| H | 122221 | 244442 | 845548 | 1000000 |

Proof of the last column: use the original seventh-clock interior carry strings. A provisional boundary bit is one for C/A/B/D/H and zero for c, because all endpoints are at least7 except the terminal5 of C and initial5 of c, and a boundary produces a carry exactly when the two endpoints sum to at least14. Whenever a low C is followed by anything other than c, its ending5 lowers the next provisional boundary bit by one. If C starts at p, this lowered bit is at i=p+7, hence contributes −10^(W−p−7) to T (not to B). This is precisely a correction −1 at the reflected c tile's positional weight. The MS-first provisional b blocks are C=1010000, c=0000010, A=11, B=100, D=1010, H=100000; the local contribution to T is ten times the opposite-oriented provisional b integer, including −1 for c. The only C→c join is the true center when δ=1, where the provisional boundary is already zero and the subtraction must not be made. Its corrective +1 is at reflected position h, giving +δ10^h. The physical exterior carry b0=1 and final extra carry1 are those of seventh_clock_charge.md; no other correction occurs at either end. Thus T really equals the sum of the last table column at actual positional weights, plus δ10^h, not an independently prescribed charge.

Three integer identities follow by local substitution and telescoping the length term 10^ell−1:

    M1−2 M0 = −1089 (100 C_L+C_H)
    10X−61 M0−(E−1) = −17433900 C_L−273339 C_H
    3(T−δ10^h)+33 M0−7(E−1)
       = −34058700 C_L+589374 C_H+600 Z+33300 Hsum.

The difference of the second and 251 times the first is 9900000 C_L. The direct local congruences are also

    T−δ10^h = 15 M0+23 M1+7 X+15 Z+30(E−1) mod 37,
    T−δ10^h = M0+2 Z mod 3.

They hold for arbitrary orientations in the listed geometry and do not require paired AA/H replacements.

### True-center necessity at 3-divisible rank

Let m≥3, Q=10^m−1, R=Q/gcd(Q,99). If Q divides M0,...,M6, the earlier order argument from nonuniform_rank_barrier.md yields m|W, E=1 mod Q, and X=0 mod Q by M4. The six-clock equation yields 1+100Z=0 mod R. If Q also divides M7, then T+1=0 mod R.

When 3|m, 37|R and 3|R (the latter since 10^m−1≡9m mod27 and gcd(Q,99) removes only two factors of3). Also 3|h, so 10^h≡1 mod37 and mod3. Mod37 the six-charge constraint fixes Z=27 (100×10≡1), and the local congruence gives T−δ≡15×27=−2. Thus T+1≡δ−1; mod3 the same conditions force δ−1 as well. Therefore **any such actual five-tile arrangement retaining rank m through the seventh clock must end the low half in C whenever 3 divides m**. This is a true-center constraint, not a statement that every such placement works. It lies outside the earlier paired-only zero-baseline obstruction because the correct center C has nonzero baseline T≡10^h.

## 2. Three independent equal-length physical controls

An interior slot is flanked by non-C tiles A or B. The following replacements leave its actual length and externally prescribed first/last carry categories unchanged. Their reflected copies are compulsory. Table entries are for a low oriented block before its positional weight. For non-symmetric AB/BA, the reflected sign is opposite; all other rows are symmetric.

| Replacement | length | Δu0 | Δx | Δt | ΔZ membership |
|---|---:|---:|---:|---:|---:|
| AA→D | 4 | 110 | 671 | −1010 | +1 |
| H→BB | 6 | −1100 | −6710 | +1000 | 0 |
| AAA→BB | 6 | 10010 | 61061 | −110110 | 0 |
| AB→BA | 5 | −990 | −6039 | +10890 | 0 |

For each row Δu1=2Δu0, Δu2=4Δu0, Δu3=8Δu0 and 10Δx=61Δu0. These are exact digit-block integer differences: for AB/BA the low u0 changes 12111→11121, x changes 83877→77838, and reflected provisional b block gives t=100110→111000. The high reflected copy has the opposite differences. The first three replacements preserve symmetry and have equal differences in the two orientations. All affected endpoints are 7/8 in X, so the adjacent-sum carry at every neighboring slot boundary remains one for the b tape (neighbors are non-C), and the local multiplication carry from the previous physical proof is one. No change touches the exterior C, true-center C/c seam, or other slots.

Let t10=10, and suppose W≡0 mod m. Mod Q, set

    a = 10^(−3)+10^(−3) = 2·10^(−3),
    d = 10^(−2)+10^(−2) = 10a.

Negative exponents mean multiplicative inverses only in this modular arithmetic; **actual slot positions are always nonnegative**. A D slot at p≡−2 and length4 has mandated reflected start W−p−4≡−2, weight sum d. H/AAA slots at s≡−3 and length6 have the two starts s and W−s−6≡−3, weight sum a.

* One AA→D and one H→BB at these phases cancel every old row and X, because d=10a. They contribute ΔZ=d and ΔT=−910d.
* At the same phase s, ten AAA→BB and ninety-one H→BB cancel M0 and X exactly, and leave Z fixed. Their ΔT=−1010100a. This is a genuinely independent seventh-charge control, not a new D count.
* For AB→BA at p≡0 and length5, the reflected sign is opposite. Put b=−990(1−10^(−5)) mod Q. Its change in M0 is b, and in T is −11b. A separate H→BB at s contributes −1100a to M0 and +1000a to T. Combining these two with coefficients chosen to cancel the old M0 leaves only −11100a times the H coefficient in T. It also leaves Z fixed.

## 3. All-rank exact CRT multiplicities

Fix every integer m≥3. Q and R as above. Define
    P713 = 7^v7(Q) · 13^v13(Q),  Qprime=Q/P713,
    Rprime=R/P713.
These are positive integers and coprime to P713; the factors 7 and 13 do not divide gcd(Q,99). All modular solves below are ordinary integer congruences, including modulus1.

Choose a neutral baseline with exterior C and center δ=1, h a multiple of m (explicit layout below). Its residues are M0=M1=M2=M3=X=0, Z=0, and T=1 modulo Q, due only to the center correction. Start with k=(R−1)/2 paired first controls. This is a nonnegative integer, k<Q, and Z≡k d, so 1+100Z≡1+2k=R mod Q, hence zero mod R. The paired controls retain the four old rows and X. Their T0≡1−910Z mod Q satisfies the exact scalar relation for an integer representative S0=1−910Z,

    10(S0+1)+91(1+100Z)=111.

Thus T0+1≡111/10 mod R. This is the central correction that changes the old paired obstruction.

To fix Rprime, choose the primary independent bundle multiplicity λ a nonnegative multiple of P713:
    λ = P713·j,
    −1010100 a P713·j ≡ −(T0+1) mod Rprime.
Since 1010100=100·3·7·13·37, a is invertible and P713 is coprime to Rprime, the gcd of the coefficient with Rprime divides 3·37=111. It therefore divides T0+1 in its modular residue, by the seam-defect identity and invertibility of10. Hence the congruence is solvable, with 0≤j<Rprime/gcd(coefficient,Rprime), choosing j=0 for modulus1. Execute 10λ AAA→BB and 91λ H→BB. These preserve M0,...,M3,X,Z modulo Q, and give T1+1=0 mod Rprime. Their contribution is zero modulo P713.

To fix P713, choose two nonnegative multiplicities α,β that are multiples of Qprime: α for AB→BA at phase0, β for the separate H→BB at phase−3. If P713=1 take α=β=0. Otherwise 10^6≡1 modulo7 and13, so b≡−990(1−10)=8910 modulo these primes, which is nonzero at both (8910=2·3^4·5·11). Thus b is invertible modulo P713, including arbitrary powers. Also −11100a is invertible there since 11100=100·3·37. Solve

    (−11100a) β ≡ −(T1+1) mod P713,
    b α ≡ 1100a β mod P713,

with β=Qprime·v and α=Qprime·w, 0≤v,w<P713, possible because Qprime is a unit. These choices cancel ΔM0=bα−1100aβ modulo P713 and Qprime, hence modulo Q. They also cancel the other three old rows and X by the exact ratios, and do not change Z. The seventh charge is changed by −11bα+1000aβ≡−11100aβ mod P713, exactly making T+1 zero. It remains zero mod Rprime since both amounts are multiples of Qprime, itself a multiple of Rprime. Thus T+1=0 modulo R=P713·Rprime. No old rank constraint is sacrificed, and no coefficient depends on a presumed future carry.

## 4. Literal finite slot layout and rank at all eight states

Construct one baseline low block starting with CB. Append the following six labeled slots in this order, padding **before** each to the listed start residue modulo m; append B immediately after every slot.

| Label | start residue | baseline tile word | changed tile word | number of changed copies |
|---|---|---|---|---|
| d | −2 | AA | D | k |
| pairedH | −3 | H | BB | k |
| a | −3 | AAA | BB | 10λ |
| h | −3 | H | BB | 91λ |
| ab | 0 | AB | BA | α |
| crtH | −3 | H | BB | β |

Padding uses A length2 and B length3. For a required residue difference choose its least nonnegative representative r modulo m, except replace r=1 by r=1+m≥4. Every such r is zero or at least2, and has form 2a0+3b0 with a0≥0,b0∈{0,1}; thus every exact padding exists. After the final B, pad before a final C so the entire block length L is divisible by m. In particular every slot is flanked by non-C guards; the initial C and final C are immutable. This construction uses actual nonoverlapping contiguous loop positions, not abstract weights.

Let N=Q·ceil(max(Q,k,10λ,91λ,α,β)/Q). Repeat the baseline block N times in the low half. Its length h=NL is divisible by m, W=2h. All old block concatenations and all local contributions to T are exactly rank neutral modulo Q: in either half each oriented block repeats N times with length L divisible by m, and N is divisible by Q. The true center is C/c and T's extra correction is 10^h≡1. Then in each labeled slot change the prescribed number of copies, independently (e.g. the first that many copies). Every count is at most N, distinct labels are disjoint even within a copy, and all substitutions have equal length. The phases, center and real widths cannot change. The reflected counterparts in the other half are changed automatically by reflection. The previous signed-loop carry telescope gives actual positive finite predecessors of widths W and W−1 with identical literal common target M0; both are nonpalindromic from their odd exterior raw sums. No rank condition is claimed for the two predecessors themselves.

After the substitutions M0,M1,M2,M3,X are zero mod Q by the exact old-row differences and CRT. Therefore M4=X+E−1 and M5=11X are zero mod Q. With W divisible by m, the inherited six-clock identity gives 10M6=99(1+100Z) mod Q. R|(1+100Z) implies Q|99(1+100Z); since 10 is a unit, Q|M6. Finally M7=11M6−99(T+1), and R|(T+1), so Q|M7.

The physical proof from compensated_rank.md applies unchanged for arbitrary tile concatenations, including final C: FFFGFG to M6, actual widths W,W,W,W,W+1,W+1,W+2; all safe. The M5 multiplication first/last corrections and reflected central boundary are exactly those of the prior proof. At the exterior C, M6 has low digits 7,5,3 and high digits 1,7,5 outside inward. Thus next raw outer sum is8 and second sum12 forces incoming high carry1. The seventh transition is a true flat, giving leading9 and units8, so M7 is nonpalindromic and has width W+2. The exact full calendar is FFFGFGF. This proves a literal, safe, simultaneous rank-retaining family for **every m≥3 through all eight states M0,...,M7**, not just a finite search for modular parameters.

## Verification and exact scope

The companion `IndependentSeventhCharge.lean` checks local oriented charges, old-row ratios, slot change constants, exact paired/independent cancellations, seam defect, CRT-eliminated charge, factor identities and local modulus center necessity. The full original decimal reconstruction, telescope, prime-power CRT solution and physical allocation are the explicit paper arguments above, not imported original Lean theorems. The exact source blob cba95c14e0bc536bf9cf5332eca05f3d36abed4e passed strict Lean 4.19.0 (`-t0`, warnings as errors) and official `lean4checker` (exit 0, all twelve printed endpoints, standard axioms only).

`independent_seventh_check.js` executes the full literal original two-source/common-target paths and M0..M7 for m=3 (W=155844, N=999, k55, λ0) and m=4 (W=1679832, N=9999, k50, λ5), all original widths, every rank and nonpalindromicity pass. The latter genuinely uses the new primary control. One 180-digit m=6 physical block isolates each of the six slot changes and compares all literal first four rows, X, and exact T derived from M6/M7; all pass, including AB/BA's opposite reflected sign. Symbolic exact integer CRT diagnostics for the chosen ranks 6,9,12,42 (including higher 7-adic power for rank42) verify modular plans and slot counts, not materialized enormous whole orbits.

This is independent charge controllability of the specific seven-clock packet, not a recursively growing finite-root orbit. The general necessity δ=1 at 3-divisible rank refutes a center without C immediately, while the new construction intentionally supplies it. The previous paired-only result remains true under its zero-baseline and pairing hypotheses. Arbitrary finite initial stock may be enormous; no temporal regeneration of D/H/AAA/AB slots is provided. M7 ends in8, whereas every mixed-width common target in the signed telescope has units1, so it is not an immediate mixed-width reentry. Later genuine return or rank recovery remains open. No Lychrel existence proof is claimed.
