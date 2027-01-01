# Rooted moving-residue flux: exact G F^h inverse, prefix obstruction, and adaptive polynomial quotient

2027-01-01, Serotine researcher 1127. **PAPER DERIVATION + EXECUTED INDEPENDENT INTEGER REGRESSION. No Lean compilation, no all-time seed, no existence claim.** Original decimal reverse-and-add only. Original `lean/P196/Core/ReverseAdd.lean` was read (blob 905926313b717f613d59096b9fe94b30d32d7ff7); toolchain specifies Lean 4.19.0. Lean/lake not installed locally. Agent 965's strict matched inverse is not repeated. This combines both carry directions with genuine Opp and exact true center. Companion `verify.js` committed at 6b4c31bec38904ab8d75f215ca21847f46f9c1bf.

## 1. Combined exact carry ledger for any G followed by h flat clocks

All rows below are full units-first raw symmetric pair-sum words, including the true singleton. Write the source length K, target length L=K+1, source s, and s[-1]=s[K]=0. A genuine growth normalization of s uses bits c[0..K] with c[0]=0, c[K]=1; pad c[L]=0 solely for the algebra of the actual appended digit 1. Let the subsequent h genuine flat normalizations use bits e^(t)[0..L], t=0..h-1, with both endpoints zero. Set M=2^h and

    C_j = sum_{t=0}^{h-1} 2^(h-1-t) e^(t)_j,
    H_j = M*c_j + C_j,  0<=j<=L.

Then 0<=H_j<2M, H_0=H_L=0, H_(L-1)>=M. The actual target raw row is exactly

    r_i = M(s_i+s_(i-1)) + H_i+H_(L-1-i)
          -10(H_(i+1)+H_(L-i)),  0<=i<L.                 (1)

Proof: the genuine growth output digits d_i=s_i+c_i-10c_(i+1), including d_K=1 with the algebraic padding above. Pairing d with its true reflection gives the formula with M=1 and H=c. Each flat raw transition has coefficient 2 on the previous raw row and the same linear carry correction at width L. Induction on h proves (1). No matched-carry restriction, artificial terminal or independently chosen carry applies.

For the mirror cut let A_i=H_i,B_i=H_(L-i), and D_i=A_i-B_i. Thus (1) gives

    r_i = M(s_i+s_(i-1))+A_i+B_(i+1)-10(A_(i+1)+B_i)
        = M(s_i+s_(i-1))+D_i-D_(i+1)-9(A_(i+1)+B_i).     (2)

In particular the integer flux is antisymmetric: D_(L-i)=-D_i. Reducing modulo 9 (hence modulo 3) preserves the exact discrete divergence. This is a single carry tape for the entire G F^h macro, not two unrelated inverse transducers.

## 2. Exact adaptive inverse with an arbitrary residue control

Given r,h, and previous cut A_i,B_i and reconstructed s_(i-1), choose ANY next control A' in [0,2M-1] and a desired residue a_i in {0,1,2}. There is at most one possible next B' in [0,2M-1]:

    B' = least nonnegative residue of
         r_i-A_i+10(A'+B_i)-M(a_i+s_(i-1)) modulo 3M.
    Reject B'>=2M.
    s_i = [r_i-A_i-B'+10(A'+B_i)]/M - s_(i-1).

This proves both integrality and the desired source residue. Conversely any physical history with that residue and chosen A' must have this B', by (2) and uniqueness in an interval shorter than 3M. No palette for s or spatial period is imposed. A' and a_i can depend on arbitrary earlier history, including recursive control.

Reconstruct cuts outward-in from A_0=B_0=0 and s_-1=0. At each cut require s_i in [0,18], and at the first s_0>0,B_1>=M. Write m=floor(L/2). If L=2m, reconstruct m source entries, require s_(m-1) even and A_m=B_m, then reflect without duplicating the singleton. If L=2m+1, reconstruct m source entries and reflect with duplication; require the genuine target singleton equation

    r_m=2M*s_(m-1)+2*A_m-20*B_m.

The final reconstructed H must be unpacked into its high growth bit and h low flat bits. Normalize the reconstructed full source row and every following row with ordinary continuous carries, checking equality with all unpacked bits, actual terminal flags G F^h, actual target r and each output nonpalindromic. These tests are necessary and sufficient, not inferred from the residue. A raw source is realized as actual decimal digits by independent mirror splits, with a positive leading digit and the even singleton halved. If the root cannot be split nonpalindromically, start at its first safe successor, provided every later genuine state is safe.

The verifier implements this exact decoder, not just the congruence. In particular the carry equality is checked after full actual normalization.

## 3. All-width obstruction: at least one adaptive residue-flux event in any nine consecutive macros

For this section macros are consecutive G followed by all flats until the next G, except that the last macro can be truncated. Every source width >=6. Call a macro prefix-pure when D_1,D_2 are both zero modulo 3, equivalently the first two entries of r satisfy r_i=M(s_i+s_(i-1)) mod 3, i=0,1. No condition on more interior carries or residues. We prove no nine consecutive macros can all be prefix-pure, even if palindrome visits are allowed.

Let x=s_0 be the raw outer pair. A genuine G has x>=9. For x=9 its first actual output raw head is 10, so no following flat is possible and D_1=c_1-c_K=-1. Thus prefix-pure implies x>=10. A G with no following flats has target head x-9<=9 and cannot be followed immediately by another prefix-pure macro. Consequently every internal edge of a run of prefix-pure macros has 1<=h<=4. The bound h<=4 follows from the actual flat head recurrence 2u+b and initial positive u (not a spurious log10(2) width bound).

At every flat the low carry after the outermost column is zero. Let b be the h-bit integer formed from the high inlets to that column. Then A_1=M, B_1=M+b, D_1=-b, and the target head y=M(x-9)+b. Prefix purity gives b divisible by 3. For an internal edge require 10<=y<=18. The complete list (x,y,h,b), directly from those intervals, is:

    (10,11,3,3) (10,14,3,6) (10,16,4,0)
    (11,11,2,3) (11,16,3,0)
    (12,12,2,0) (12,15,2,3) (13,16,2,0)
    (14,10,1,0) (15,12,1,0) (16,14,1,0)
    (17,16,1,0) (18,18,1,0)

This is not a cap census. The following physical implications apply at every width >=6, with arbitrary inner carry and true center.

Let a=s_1. Immediately after the growth the new second pair is

    z=(a+1) mod 10 + x-10+beta,

where beta=0 for a<=8, beta=1 for a>=10, either actual bit for a=9. At any following flat the low inlet into this second pair is zero. For high inlet b_1 into the outermost column, and inner high inlet b_2 into the second column, the next second pair is z mod10+(z+b_2) mod10; b_1=floor((z+b_2)/10). Hence b_1=0 entails z<=9 and the new value 2z+b_2. b_1=1 with z=9 entails b_2=1 and the new value stays 9. b_1=1 with z>=10 gives 2(z-10)+b_2. Also the final second pair a' obeys a'=M(x+a) mod3 by prefix purity.

* 10->14 has h=3,binary b=110. The first two b_1=1 force z=9: z>=10 has next value <=1 and cannot sustain the second b_1=1. The last b_1=0 then makes a'=18. At 14->10, a=18 gives z=14, incompatible with b_1=0. Thus 10,14,10 is impossible.
* 10->16 has h=4,b=0. Four flat low high-inlets force z<=1, hence a=0 or9; target a'=1 mod3. At 16->14, b=0 requires source second value in {0,1,2,9,10,11}; intersecting the residue gives 1 or10. Both give z=8, and the final residue 2(16+a')=1 mod3 forces the next second value 16. At 14->10 this gives z=12, impossible. Thus 10,16,14,10 is impossible.
* 11->16 has h=3,b=0. The three flats force z<=2, hence a=0 or9; target a'=1 mod3. The same 16->14->10 argument applies. Thus 11,16,14,10 is impossible.
* 11->11 has h=2,b=11 binary. The first two high-inlets 1 force z=9 (z>=10 would become <=3). This requires a=7 or16 and yields a'=9. The same macro cannot immediately recur. Thus 11,11,11 is impossible.
* 12->15 has h=2,b=11 binary. Both high-inlets 1 require z=9 (a>=10 at z would give next <=5), hence a=6 or15 and target a'=9. At 15->12, b=0, z=5 or6, and the target residue is 2(15+9)=0 mod3, so the second pair becomes 12. At head12 with second pair12, z=6, incompatible with either 12->12 (two b_1=0 require z<=4) or 12->15 (requires z>=9). Thus 12,15,12,12 and 12,15,12,15 are impossible.
* 18->18 has h=1,b=0. Its second pair must initially be 0 or9; z=8 or9 so the target second value >=16. The next 18->18 cannot recur. Thus 18,18,18 is impossible.
* 12->12 has h=2,b=0. Initially a in {0,1,9,10}, because z<=4. For a=0, z=3; a=1 or10, z=4; a=9, z=2 or3. The two flats yield a' in [4z,4z+3] with a'=a mod3. The only possibility allowing another 12->12 is a=a'=9,z=2. Since x=12, a=9, z=2 means beta=0, and the high inlet from the third source coefficient w to the second source coefficient is zero. The low carry through the first two source coefficients is 1. Immediately after G, the third raw pair therefore is (w+1) mod10+9; w<=9. The two F updates of the second pair are 2->4->9, so their inner high inlets are 0,1 respectively. In particular the third post-G pair must be <=9 (otherwise the first of these inner high inlets would be 1). This forces w=9 and the third post-G pair to be 9. At the first F its low and high incoming carries are 0 (since the second pair is 2 and its outgoing high carry is 0); it becomes 18. At the second F, its low inlet is again 0 (second pair 4), so its target value is 16 or17. If the second macro could also be followed by a third 12->12, the same argument applied to that second macro requires its third source coefficient to be 9, a contradiction. Thus 12,12,12,12 is impossible. This is a physical third-column argument, not a choice of a fictitious center port.

The resulting directed graph with those forbidden contiguous paths has no path of eight internal edges. Analytically, before first reaching 10 in its component, at most three edges are possible (13 or17->16->14->10). After reaching 10, its 14 branch stops before returning 10, its 16 branch stops after 14, and its longest 11 branch is 10->11->11->16->14, at most four edges. The {12,15} component allows at most two consecutive self-edges at 12 and then at most 12->15->12, with at most one initial edge from 15. At 18 only one self-edge is possible. Thus at most seven internal edges. Nine consecutive prefix-pure macros would have eight internal edges, contradiction.

Therefore every nine consecutive physical macros must activate nonzero mod-3 flux at cut 1 or 2 in at least one macro, independent of all interior behavior. This proves an all-width obstruction to pure Pascal smoothing even with genuine Opp; it does not exclude adaptive residue controls, and is not an existence certificate.

## 4. Constructive pivot: nonzero adaptive polynomial flux with exact bounded-root degree

Let S,R be source/target raw polynomials over F_3, and J(X)=sum_{i=0}^{L-2} D_(i+1) X^i. Equation (2) gives

    R = M(1+X)S + (X-1)J                    over F_3.

J is antisymmetric at its declared degree L-2 (padded zero coefficients allowed). For m growth macros already completed, seek S_m=(1+X)^m P_m where P_m has declared degree d, symmetric, and true source width d+m+1. This is a variable-length Pascal tape, not a fixed spatial period. Preserving the next rank is equivalent to requiring J_m divisible by (1+X)^(m+1), since X-1 is coprime to X+1 in F_3. Then J_m=(1+X)^(m+1)Q_m, with declared degree d-1 and antisymmetric Q_m, and the exact quotient update is

    P_(m+1)=M_m P_m+(X-1)Q_m.

This is a nonzero-flux moving-control route: Q_m need not vanish, can vary arbitrarily with m, and must encode actual carries through the CRT inverse and full physical checks. The prior obstruction forces nonzero near-head flux regularly. For d=0 or1 the antisymmetric quotient Q_m is necessarily zero, hence no infinite lift in these ranks. For d=2, Q_m=a_m(1-X) with a_m in F_3; its first two flux coefficients are a_m and m*a_m modulo 3. This is a candidate for adaptive control, NOT a physical realization or a fixed-palette claim. At Frobenius scales, (1+X)^(3^k)=1+X^(3^k), so expanding separated residue patterns can be represented without storing an infinite source.

**Bounded root is derived, not silently assumed:** fix d and choose terminal physical width d+N+1 at macro depth N, or require the terminal residue polynomial have that exact degree and nonzero actual outer residue (raw symmetry then fixes the true width). Each verified inverse macro removes exactly one true digit. Every complete depth-N genealogy has root width d+1, irrespective of h and of how many Opp sites occur. There are finitely many canonical decimal roots of that width. If genuine safe full inverse genealogies exist for arbitrarily large N, pigeonhole selects a finite root occurring at unbounded depths; determinism of the original reverse-add gives its all-time safe orbit. If using the first safe successor instead, its width is at most d+2. No inverse-path compatibility beyond common actual finite root is assumed.

The unresolved constructive step is to prove arbitrarily deep **physical** lifts of this nonzero-flux quotient evolution, or exhibit one forward-invariant lift. A degree condition, modular quotient or unconstrained inverse choice alone is insufficient. Next: allow P,Q to vary, seek a recursive selection of the A' control from section 2 that passes all actual carry layers and true center while maintaining rank; if rank cannot be preserved, allow bounded root-degree reparameterizations with explicit actual width ledger. Do not repeat the zero-flux approach.

## 5. Executed independent controls

Run `node verify.js` from this directory. The script uses literal arbitrary-precision integer n+reverse(n), independently recomputes raw words and normalizes carries, checks the full combined identities and redecodes each actual macro via the CRT. Executed in the connected JS runtime:
- 360 deterministic arbitrary positive roots, 80 original clocks each; 11844 actual growth macros, 459228 exact column identities and CRT checks on every macro.
- h=0,1,2,3,4 counts 1781,5946,2058,1535,524; both actual target center parities, 5836 odd and 6008 even.
- 34962 counted raw9 opposite incoming-carry occurrences in flat layers, 11770 macros with every output safe. Palindrome-containing controls intentionally included for the universal obstruction.
- exact local second-column relation 69 tuples, verifies the seven forbidden paths using only the physical second-column inequalities above; third-column proof is analytical. Allowed head path counts at internal edge lengths1..8: 13,16,16,15,10,5,2,0.
- observed longest prefix-pure run 3, 9736 macros with nonzero flux at first or second cut. These observed counts do not prove the all-width result; the preceding algebra does.

Initial verifier attempt had an in-place JS array reversal bug in the odd-target decoder. Fixed by copying before reversing; complete successful regression is the committed source. No Lean kernel execution or official replay. No nonstandard axioms or proof placeholders used. P196 remains unresolved.
