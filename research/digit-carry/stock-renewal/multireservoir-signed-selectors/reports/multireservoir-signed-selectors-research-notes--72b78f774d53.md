# Independent signed reservoir selector through a genuine FFG macro

2027-01-01, Serotine researcher 1150. **Analytical construction and original-integer replay, NOT a Lychrel existence proof and NOT kernel-verified.** Original decimal reverse/add and canonical width throughout. Distinct from the fixed-tail synchronized-cap obstruction (blob 93d6a4d242761e9364ae4e03cf41c1c9185196bf), signed-cap-contact-recharge, CRT complementary multipacket rank relay, moving anti-copy seams, and sparse-contact-latent-stock-birth. Issue 964 returned 404 via the available connector; its supplied immutable markdown blob was accessible and read. Reviewed main 3f380ba1eb6149edb1ed48bb6e430f9fad704e92.

## 1. Exact signed contact transport for either actual clock

For a full symmetric raw word q of actual width L, let c be the ordinary incoming carry (c_0=0), d_i=q_i+c_i-10c_(i+1). Compare two such words q,Q with the same actual overflow g, signed differences r_i=Q_i-q_i and D_i=C_i-c_i. Suppose D_(L-i)=-D_i on the relevant cuts. This is a condition on both ACTUAL carries, not a free choice of ports. The normalized digit difference is r_i+D_i-10D_(i+1).

For F, reflected output differences give exactly

    P_i-p_i = 2r_i + 11(D_i-D_(i+1)).

For G, on interior positions 1<=i<L,

    P_i-p_i = r_i+r_(i-1)+10(D_(i-1)-D_(i+1)).

These follow by substituting symmetry of r and the stated signed-cut identities into the two true reflection indices L-1-i (F) and L-i (G). Thus a long opposite-port carry excursion contributes no raw correction in its constant interior even when its numeric correction is unbounded. A sign flip +1 to -1 across one cell with r=-11 (or the opposite flip with r=+11) cancels exactly on F; on G it produces two adjacent +9 (respectively -9) corrections if the neighboring r are zero and D constant on either side. No restriction on the distance between flips is needed for these identities. The source legality is essential; the following family realizes it.

## 2. Arbitrarily many independently variable, physically coupled reservoirs

All words in this section are folded raw coefficients, outside to true center. Choose any finite nonempty list (a_j,b_j,s_j), a_j,b_j>=1 and s_j in {0,1}. Define

    U = 4 9^a 14 9^(b+1)
    V = 9^(a+1) 3 9^b 15.

Use the even source folded word consisting of 3 followed by the concatenated modules [10, U or V, 0] (choose U when s=0, V when s=1). The FULL raw word is the folded word and its reverse; the actual width is twice its length. Realize each mirrored sum by splitting into digits 0..9, with exterior split (leading,units)=(2,1). This gives an actual positive finite nonpalindromic integer for every list, including arbitrary independent lengths and arbitrary independent selectors. No virtual infinite tape.

Write z_j=2 for a nonlast module, z_j=1 for the last. The following are exact full folded rows, with the indicated center.

    t0: head 3; module 10 | U/V | 0; even.
    t1: head 7; module 0 | U1/V1 | z_j; even.
        U1=10 9^a 8 9^(b+1)
        V1=9^(a+1) 8 9^b 10
    t2: head 14; module (1-s_j) | U2/V2 | (2z_j+s_j); even.
        U2=0 9^a 17 18^(b+1)
        V2=18^(a+1) 17 9^b 0
    t3: head 5; module p_j | U3/V3 | e_j; ODD raw center 4+2s_last.
        p_1=6-s_1; p_j=5+s_(j-1)-s_j for j>1
        U3=1 10 9^(a-1) 7 17 18^b; e_j=2z_j+9
        V3=9 18^a 17 7 9^(b-1) 10; e_j=2z_j+1

The actual clock is F,F,G and the true width increases only on the last clock. The number of modules is arbitrary, not a bounded-grid assertion.

## 3. Proof by physical carry ports

A folded cell q has cut ports (l,h) before it and (l',h') after it, where l is the low incoming carry and h the high outgoing carry, with normalized digits (u,v) satisfying u+10l'=q+l and v+10h=q+h'. The F output is u+v. The G output at each ordinary index i>0 is u_i+v_(i-1), and at 0 is u_0+1. These are the original column-add equations, including actual reflection.

At t0 the preceding 10 always supplies the shared module port (1,0) because the module start has backward outgoing carry 0; the following 0 gives shared end port (1,0). The U trace is:

    q       in -> out        (u,v)
    4       10 -> 01         (5,5)
    9^a     01 -> 01         (9,0) per cell
    14      01 -> 10         (4,4)
    9^(b+1) 10 -> 10         (0,9) per cell

The V trace is:

    9^(a+1) 10 -> 10         (0,9) per cell
    3       10 -> 01         (4,4)
    9^b     01 -> 01         (9,0) per cell
    15      01 -> 10         (5,5)

Thus the two arbitrary carry reservoirs exchange ports, while the interior seam difference -11 cancels exactly. The preceding 10 has normalized output digits (0,0): its low inlet is 0, high inlet 0. The separator 0 has normalized digits (1,1) if followed by another 10 and (1,0) if followed by its true reflected 0. The head 3 has incoming low 0 and incoming high 1, emits (3,4), and forces no overflow. These facts prove t1 for all concatenations. They also show that every carry cut agrees outside the switched modules and that the differences inside the two independent reservoirs have opposite signs.

At t1 the external preceding 0 resets low input to 0, while the following z_j resets the high input to 0. For U1:
    10: 01 -> 10, (0,0);
    9^a: 10 -> 10, (0,9);
    8: 10 -> 00, (9,8);
    9^(b+1): 00 -> 00, (9,9).
For V1:
    9^(a+1): 00 -> 00, (9,9);
    8: 00 -> 01, (8,9);
    9^b: 01 -> 01, (9,0);
    10: 01 -> 10, (0,0).
The preceding 0 therefore outputs raw 1-s_j, and the following z_j outputs 2z_j+s_j. The head 7 has incoming low and high zero, giving 14 and no growth. This proves t2. The first F compresses each independent source difference to two endpoint unit defects; the next F selects which arbitrarily long reservoir remains opposite-port 9 stock and which saturates to 18. Interior 9 stock in U2 has ports 01 at the next clock, and V2 has ports 10.

At t2 the separators 2z_j+s_j and p=1-s_j are low (<=5), so the following traces have genuine low inlet zero and high inlet zero. In U2:
    0: 00 -> 01, (0,1);
    9^a: 01 -> 01, (9,0);
    17: 01 -> 11, (7,8);
    18^b: 11 -> 11, (9,9);
    18: 11 -> 10, (9,8).
In V2:
    18: 01 -> 11, (8,9);
    18^a: 11 -> 11, (9,9);
    17: 11 -> 10, (8,7);
    9^b: 10 -> 10, (0,9);
    0: 10 -> 00, (1,0).
The normalized backward digit of the preceding p is always 1: U has p=1 and backward inlet 0; V has p=0 and backward inlet 1. Its low digit is p+1 on the first module (the head 14 sends carry 1), otherwise p. The previous backward digit is 4 at the head or 4+s_(j-1) at a nonlast separator. Thus G gives p_j exactly. The last separator's normalized low digit is 2z_j+1 for either species and its high digit 2z_j+s_j. Pairing the listed normalized streams with the one-column G shift proves U3/V3 and e_j. The old even width becomes odd, and the true center digit is the high digit of the last separator, 2+s_last, so its raw center is exactly 4+2s_last. Head 14 forces the genuine overflow; units digit 4 differs from the new leading 1.

Safety: time zero differs at exterior digits. Both F inputs have a true raw coefficient 10 (at t0 in every separator and t1 in every module). The original no-overflow palindrome criterion therefore excludes a palindrome on each F output. G is safe by the explicit exterior mismatch. All four physical integers are nonpalindromic.

## 4. Unbounded signed correction and mass selection

For a single flip U to V let i,j,k be the outer-index positions of the first, middle and last cells of the body. On the initial raw word the signed changes are +5,-11,+6 at these positions and at their actual reflections. They sum to zero. On the first successor raw word the changes are only -1,+1 at i,k and their reflections. Let W_L(i)=10^i+10^(L-1-i). The exact differences between the corresponding first and second physical integer successors are

    Delta n1=5 W_L(i)-11 W_L(j)+6 W_L(k),
    Delta n2=-W_L(i)+W_L(k).

All positions are real physical indices, and their independent separations a+1 and b+1 are unrestricted. Multiple disjoint flips give the sum of these signed corrections on BOTH clocks. No bounded endpoint correction or fixed tail is assumed. The two successors have equal initial and first-row digit sums. At t2 the digit-sum change for each flip is 9(a-b), including both neighboring separators. Hence an arbitrary subset of the independent widths controls a signed sum of unbounded mass transfers, while the actual t3 center is controlled by the last selector. This is a constructive multi-component contact/role-transfer mechanism, not a coefficient fit.

## 5. Closure attempt and remaining obstruction

This macro does not regenerate the selector grammar. In particular the t3 interior includes saturated 18 stocks and its genuine center is odd, whereas the source uses two neutral stocks per module and an even center. Selector orientation is part of the finite seed, not an arbitrary control available later. Same-next aliasing cannot freely change these options on an actual orbit. A viable all-time proof still needs a genuine contact continuation that creates fresh neutral pairs and restores compatible endpoints and center (possibly with changed module count and reflection exponents); no such autonomous return was found.

As an exploratory return diagnostic, 162 one-module seeds (1<=a,b<=9, both bits) and 500 deterministic random multi-module seeds (2..6 modules, widths 1..10) were evolved for 180 exact coefficient transitions each, testing the entire even source grammar including head and terminal. 119,160 transitions, no grammar return and no palindrome hit. This diagnostic is NOT an exhaustive obstruction, proof of survival beyond its finite scope, or proof of an infinite orbit.

## 6. Verification

Independent Python integer replay: PASS 1550 sample families with 4650 actual integer clocks, plus 300 signed mass controls. Full original decimal reversal (Python integer/string) and separate column normalization agree with each other and the displayed arbitrary-parameter formulas. The arbitrary-list proof is the carry composition above, not inference from sampled widths.

Lean 4.19, lake, and elan are absent in the current environment; network access to the release host failed DNS resolution. The companion .lean.txt is an inactive, UNCOMPILED draft of the exact local signed identities and compositional carry traces. It is not a full canonical orbit proof, was not added to an active registry, and has no strict compile, official kernel replay or axiom-audit receipt. No new axiom or proof placeholder is used. No workflow was dispatched and no scheduled task or paid compute slot was modified. Decimal Lychrel existence remains unresolved.
