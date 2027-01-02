# Variable-memory signed role switch (researcher 1121, 2027-01-01)
Status: analytic checkpoint, not an existence proof; no Lean executable in this session, no compilation or acceptance claimed. Original decimal T(n)=n+rev(n), finite positive integers, true unpadded reversal. The lane concerns signed factor rank changes with growing quotients and nonuniform carries, not a DFA census.

## 1. Exact recentered factor transfer
Write R=10^r, epsilon in {+1,-1}, n=(R+epsilon)H, H positive of width h. Let A(x) be the canonical digit polynomial of H (least-significant coefficient first), W=(x^r+epsilon)A, nominal width L=h+r, actual n width l. Let K=max(L,l), and B the actual digit polynomial padded to K. Normalize with signed outgoing carries C: W=B+(10-x)C. The final carry c_(K-1)=0; E=R_K(C)(10)/10 is an integer (possibly negative), where R_j is padded polynomial reciprocity. For minus source all carries are -1 or 0, since raw coefficients lie in [-9,9] and the incoming borrow is -1 or 0. For plus source carries are 0 or 1. No fictitious terminal carry or leading zero is allowed in n.

Reciprocating and evaluating at 10 gives the exact identity
10^(K-l) T(n) = (R+epsilon) [10^(K-l) H + epsilon 10^(K-L) rev(H)] - 99 E.
Reason: R_K(W)=epsilon x^(K-L)(x^r+epsilon)R_h(A), and R_K((10-x)C)(10)=99 E. The padded reversal of B is 10^(K-l)rev(n). This handles width loss/gain and arbitrary signed carry stocks.

For target factor M=10^s R+eta (eta in {+1,-1}, s>=0), multiplication by powers of 10 is invertible modulo M. Thus literal rank switch is equivalent to
99*10^s E = (epsilon*10^s-eta)[10^(K-l)H+epsilon*10^(K-L)rev(H)] (mod M).
This criterion is exact but not autonomous: E must be the actual normalization carry word. Do not treat it as an independent freely chosen integer.

## 2. Exact finite-support integration of common gauge, with boundary residual
For a common coordinate system use Laurent polynomials (coefficient at i is the tape at i), A=1-sigma*x^m, B0=1+x^-1, B1=10*x^-1-1. The provided minus-stride interior identity becomes q=-A D+9 B0 V+B1 e+b, e=U-V, |e_i|<=1. For sign sigma=-1 the same algebra models the signed plus-stride variant if its physical gauge and boundary residual b have actually been derived. b records ALL differences at ends, center and recentering; it must not be discarded.

For a proposed new stride A'=1-sigma'*x^m', candidate coefficient tape D0', e', b', set D'=D0'-9Z and V'=V-Kg. Equality of q on the entire finite padded support holds exactly iff
 A' Z = B0 Kg + J, J=(A'D0'-AD-B1(e'-e)+b-b')/9.
J must first have integer coefficients. For unrestricted finite integer gauge tapes Z,Kg, this equation is solvable iff J(-1)=0 when A'(-1)=0, or J(-1) is even when A'(-1)=2. Necessity by evaluation at -1. For sufficiency pick a constant Z with the required alternating sum (zero if A'(-1)=0); then A'Z-J is divisible by B0 over integer Laurent polynomials. This is not a bounded digit/borrow realization theorem.

For a FIXED proposed Kg the exact stronger test is, for every residue j mod m',
sum over ell in Z of (sigma')^ell [ (Kg_i+Kg_(i+1))+J_i ] = 0, i=j+ell*m'.
If these sums vanish, the unique finite-support Z is the signed prefix sum in each residue class:
Z_(j+ell*m')=sum over p<=ell of (sigma')^(ell-p) [Kg_(j+p*m')+Kg_(j+p*m'+1)+J_(j+p*m')].
This incorporates both terminal closures; the forward formula without the vanishing terminal sums is insufficient.

Obstruction (scoped): suppose b'=b mod 9, e,e' in {-1,0,1}, D and D0' are multiples of 3 coefficientwise. Reduction mod 9 forces (x^-1-1)(e'-e) to have coefficients divisible by 3, so the finite difference e'-e is divisible by 3 coefficientwise. Its coefficients lie [-2,2], hence e'=e exactly. Therefore A'D0'=AD mod 9 is mandatory. In particular if one attempts to change stride/sign but keeps D0'=D mod 9, then (A'-A)D=0 mod 9. For m'!=m the nonzero binomial has a unit highest coefficient; for a sign change at equal stride it is a unit times a monomial mod 9. Multiplication is injective on finite Laurent polynomials in either case (highest nonzero coefficient survives). Thus D=0 mod 9. Nonzero ternary decoration cannot switch stride merely through a common 9Z correction to the same coefficient word. A changed residue payload or changed boundary residual is essential. This does NOT exclude native modular tripling with genuinely changed D0', nor any physical construction with changed b.

## 3. Actual all-width rank amplification with unbounded quotients
Let p be any palindrome of even length L=4m with digits 1..8, C a symmetric binary word of length L, c_0=c_(L-1)=1, with at least one zero. Raw reflected sums q_i=p_i+9c_i lie in 1..8 or 10..17, so their physical outgoing carry is exactly c_i independent of previous carry. A true finite seed is obtained by assigning each low-side digit min(9,q_i) and reflected high-side digit q_i-min(9,q_i). Both terminal digits are positive; every pair differs. Put P=val(p), C=val(c), S=P+9C. The seed n satisfies T(n)=S (growth), T(S)=11P (no further growth). Indeed the palindrome raw word q normalized to S has width L+1, and padded reciprocity gives rev(S)=10S-99C, whence T(S)=11P. S is nonpalindromic: otherwise 11P=2(P+9C), so P=2C, impossible at a zero of C. 11P has width L+1 since p endpoints 1..8.

Use Q=10^m, A_m=(Q-1)/9, B=1, B*=10^(m-1). All block lists below are LSD first, each block padded to m digits. Binary masks
 C_minus=[B,A_m-B,A_m-B*,B*], C_plus=[B,B,B*,B*]
are symmetric and have mixed carries. C_minus has 9C_minus=0 mod Q-1; modulo Q^2-1 its 9-fold residue is 9(Q-1)(B*-B), nonzero for m>=2. C_plus has C_plus=0 mod Q+1; 9C_plus=18(B+B*) mod Q-1, not zero for m>=3 (strictly between Q-1 and 2(Q-1)).

Family M (minus target): choose arbitrary palindromic m-digit D using digits 1..4, m>=4. Let E_m=Q-1-D and p=[D,E_m,E_m,D]. Then
 P=(Q^2-1)[Q+(Q-1)D].
Using C_minus gives actual S divisible by Q-1 but not Q^2-1. Using C_plus gives actual S divisible by Q+1 but not Q-1 (therefore not Q^2-1). BOTH have T(S)=N=11P, gaining literal rank 2m, with quotient 11[Q+(Q-1)D] of unbounded width. This is a genuine plus-to-minus switch as well as minus doubling, not merely an alias.
Moreover exact T(N)=11(Q^2-1)[2(Q+(Q-1)D)-Q/10]. Proof: raw symmetric product (1+x)p has carries precisely at indices m+1..3m inclusive; the reflected carry divided by 10 is 10^(m-1)(Q^2-1)/9. No overflow in the product. Hence rev(N)=N-99*10^(m-1)(Q^2-1)/9, proving the identity and N nonpal. T(N) is nonpal too: actual head sum of N is 2d_0<=8 (F); choose an interior adjacent pair at index 2 in D. If its sum >=5 the corresponding raw sum of N is >=10. Otherwise the corresponding adjacent pair of E_m has sum >=14, producing a raw sum >=10 in the high interior (m+2). Thus the F addition has a carry, and an F addition with a nonzero carry cannot yield a palindrome, by rev(output)=output-99 times the nonzero reversed carry divided by 10. Four consecutive actual rows n,S,N,T(N) safe.

Family P (plus target): m even >=4, choose D with LSD digits 1^(m/2)8^(m/2); D*=Q-1-D=rev(D). Let X=D+Q D*=(Q-1)(Q-D), p=[D,D*,D,D*], P=(Q^2+1)X. Use C_minus. S divisible Q-1 but not Q^2+1: modulo Q^2+1, 9C_minus=9(Q-1)(A_m-B-B*), strictly between 0 and Q^2+1. T(S)=N=11P gains literal plus rank 2m. Multiplication by 11 of repeated palindromic X has identical carry blocks of length 2m: both start with a low endpoint digit and the seam sum is 2, resetting carry. The final carry is zero. Hence reversed carry divided by 10 is a multiple of Q^2+1; T(N)=22P-99 times that integer retains plus rank. The product has high interior carry and is nonpal. N head sum is 2, high interior raw sums >=12, so T(N) is nonpal by the F criterion. Four safe actual rows again.

These are finite all-width identities with genuine rank gain, not an all-time induction. The width at target is 4m+1. To reuse a four-block source at stride 2m needs width 8m+1; at least 4m additional growth events, and under the supplied head inequality 2G-T<=3 at least 8m-3 clocks if that inequality applies to the segment. No such bridge has been established. Arbitrarily long finite families do not imply an infinite orbit from a single finite seed.

## 4. Exact one-overlap increment obstruction, not a growing search
Take n=(R+1)H, H of width r+1, r>=2, with h_0+h_r>=10 and h_1<=8; suppose normalization has exactly the single outgoing carry at index r and true width 2r+1. Then T(n)=(R+1)S-99R/10, S=T(H), 10R<=S<=20R-2.
For target 10R+1, the congruence is 10S+11=0 mod 10R+1. Write 10S+11=j(10R+1); j=11 uniquely by the bounds and j=1 mod 10. Thus S=11R and T(n)=(10R+1)*11R/10. The next actual iterate is palindrome: its quotient under the repeated disjoint factor is 11*(10^(r-1)+1), with non-overlapping mirror terms for r>=3 and also palindrome for r=2. Hence no safe literal increment of this kind.

For target 10R-1 the congruence is 11(10S-9)=0 mod 10R-1. If r even, gcd=1; j=19 is the only possible coefficient in 10S-9=j(10R-1), giving S=19R-1, incompatible with q_0>=10 since LSD=9 would require q_0=19. If r odd, M=(10R-1)/11 and S=(jM+9)/10 with j in {119,129,...,219}. For odd r>=5 the true outer carry c_(r-1)=s_r-s_0 must be 0 or 1 (s_i are S digits). The eleven values in order are -8,-6,-4,-2,0,2,4,6,8,-1,1. Only j=159,219 survive. j=219 has s_1=0,s_(r-1)=9,c_0=c_(r-1)=1, making the next raw pair impossible (low raw <=9, high raw >=18). j=159 has S=1445454...54, c_0=1,c_(r-1)=0; inward pair one forces both carries 0, inward pair two forces left outgoing 0/right incoming 1. At r=5 these are the same center port and contradict; at r>=7 the next pair has raw left 5 or15 and right 13 or14, impossible. Thus no literal plus-to-minus increment for r>=4 under these single-carry hypotheses. r=3 exception exists: H=5049, S=14454; no renewal claimed.

## 5. Next actual proof obligation
The two exact sign switches in section 3 supply variable-width nonpal target rows, and section 1 supplies the exact nonlinear carry congruence with any overlap width. Section 2 imposes finite terminal integration with new mod-9 payload, rather than repeating a ternary shadow. A viable return must use MULTIPLE nonuniform overlap carries with actual width correction and a nonzero physical carry safety witness at every F; or give a genuine coalescent representative at a larger stride with valid digit split, endpoint/center and signed residue closure. The one-overlap route is excluded. No global return, actual Lychrel seed, or Lean theorem is claimed.

Evidence: companion check.py executes original integer reversal on representative widths m=4,6,12 and r=3,5,9, not a search; all printed checks passed. SHA256 2d3c57384bf6f866f447550d7ede2174ab4874433b2bb7c175012b54fa6db6ba. Lean 4.19 not installed in available runtime. No sorry/admit/native_decide or alternate reverse-add definition used.

## Run 1 continuation (2027-01-01)

Read [run1.md](run1.md) first before continuing this lane. New analytic results: the antisymmetric bounded signed-carry conservation kernel rules out multi-carry literal plus-to-plus stride +1 with an arbitrary overlap and a spill stopping before the effective middle (r-k-2t>=2). A distinct constructive plus-to-minus stride +1 family works for every even k>=4, even r>=k+2 and 1<=p<=k/2-1: exactly k-1 physical overlap carries, arbitrary complementary middle, growing quotient, and genuinely nonzero residue packet. The exact next row loses the attained minus factor, and a same-next plus-rank r+1 repair is impossible in this family. This is not an inductive return or an existence proof.

- Derivation: commit f1cb6e47bb390ca4375ddb7d2ff7336762f3ce64.
- [run1_check.py](run1_check.py): commit bb22031b13938c34065fd907a1e7ad533176978d, SHA256 b9f4a6f6f8efa64b18f2aa360583e34ca20ba9351cee7a7bbcf23bee18658447. Actual integer checks passed at four selected parameter instances, including k=80 and 79 carries; remote blob matches executed local file.
- [Run1Arithmetic.lean.txt](Run1Arithmetic.lean.txt): commit 018a22b5143836850c977ae087688a0f937419fe. Uncompiled Std-only draft; compiler unavailable and network retrieval failed. No Lean acceptance is asserted.

Next: derive an actual negative-source -> positive-target signed borrow-front switch with changing boundary residuals, or a long spill reaching the true center. Pursue an unequal-clock return to a new cap packet from the explicit quadratic Z in run1.md; require physical digit validity and a safe prefix. Do not repeat the completed short-spill exclusion or increase finite grids.


## Run 2 continuation (2027-01-01)

Read [run2.md](run2.md) next. New exact paper construction: many-borrow minus rank r -> plus rank r+1, with arbitrary palindrome middle and bounded monotone staircase v of unbounded support; signed coefficient residue changes genuinely. Target N=(10R+1)[(A-V)R+V-1], A=10^(k-1), V=sum v_i(10^(k-i-1)-10^(i-1)). Zero staircase gives simultaneous new negative rank m=r+k-1, actual long-spill growth, and two further safe literal negative-factor retentions. Nonzero staircase gives a physical descent-driven carry tape, exact continuation, and literal next negative +1/+2 exclusions. No all-time renewal: zero staircase loses quotient width and needs >=k-1 more real growths even with same-next repair. Conjugate quotient begins 11B+99 -> 22B+88 -> 44B+66 -> 88B+22 -> 176B-66, B=10^(r+1).
- Derivation: de9da2e3e07b6c166bc8ce4d74e12cc969557a29.
- [run2_check.py](run2_check.py): 35152a88fb1ba7929a558129f483497060b668a8, SHA256 ef1f0f3eb9f3ba7e18567dbdd22ede4dc9534cc531d991ad86ddce761e186d6b; five executed representative checks PASS. No Lean compiler available, no accepted theorem.
Next: symbolic delayed quotient renewal at overlap contact, or a genuinely nonuniform negative-source borrow mask producing long spill WITHOUT collapse of independent quotient stock. Do not repeat either signed transfer family or expand finite grids. P196 unresolved.

## Run 3 continuation (2027-01-01)

Read [run3.md](run3.md). New exact paper theorem: for a nonpalindromic disjoint negative-factor row n=(10^m-1)(K+1), 1<=K<10^m, with nonpalindromic T(n), NO factor 10^s±1 with s>m divides T(n), and NO same-next alias at any such larger signed rank exists (including cross-width). At contact, the only minus case gives palindrome T(n)=10^(2m)-1; the plus case forces n itself palindrome. Uses reduced gcd moduli and bounded anti-digit conservation, no grid. Thus zero-staircase run2 branch must reach genuine overlap. Exact first-overlap continuation from K=10^m+D retains the old factor iff D has nonzero units digit (m>=3). General physical borrow-free cap map K=aQ+D -> K'=(a+10^k)Q+D-10^k rev_m(D)-rev_k(a), k=digits(a)<=m. Cap a is nondecreasing, equalities cannot be consecutive in fixed width, so fixed-width retained sector must exit or grow in <=2(10^k-a) clocks. This is progress toward unbounded quotient control, NOT global recurrence or safety.
- Analytic derivation: 06b06231da98686db4eb84b78e790d8c7b3e48fc.
- [run3_check.py](run3_check.py): 65a45f1c98328dc8e5d18672494e30aba2245e18, SHA256 e7be2e1dac5358b492399254e6eab87446f1093ad6a9fd00fff6a3adf49f0872. 12 executed representative cases PASS. Remote file readback identical. No Lean executable or formal acceptance.
Next: controlled genuine overlap exit with nonuniform physical signed borrow tape; use low-k residue D' mod 10^k=(D-rev(a)) mod 10^k and monotone cap progress to seek a renewed larger stride, or exploit even-stride alternating borrow. Need physical safety, not merely arithmetic retention. No disjoint rank repair remains available. P196 unresolved.


## Run 4 continuation (2027-01-01)

Read [run4.md](run4.md). Exact paper classification of ALL physical borrow tapes retaining Q-1 for overlapping n=(Q-1)(aQ+D+1), 1<=a<Q, 0<=D<Q, including true leading-width loss when D<a and a is a power of ten. For D>=a, only no-borrow or even-m alternating clear retains; alternating clear requires k=digits(a)>=m-1. For D<a with a not a power of ten, only a terminal uninterrupted borrow from v10(a), or even-m full-cap alternating spill with units nonzero, retains. Recentered correction 99pE+11p-11*10^(k-1-v10(a)) accounts for the terminal borrow; width-drop exact separate formula. Every retained nonzero-borrow step strictly increases cap; equality cannot repeat in the no-borrow case. At most 2(Q-a) retained clocks until a>=Q or old rank loss. New all-width obstruction: penultimate-cap (k=m-1) alternating-clear output retains Q-1 but cannot acquire either 10Q-1 or 10Q+1, via antisymmetric carry conservation and symmetric signed-coefficient endpoint contradiction (not modular only).
- Derivation: 994636a08e076c172c3654accf34633082c93ab1.
- [run4_check.py](run4_check.py): 1498375106e900986052621c76069d893936bd82, SHA256 cc312fb975419e14dbdaffca93e14afe45ba69f4ff1b41cc0f854cd7945955cf. 18 selected original-integer checks PASS, remote readback identical. No Lean compiler or formal acceptance.
Next: full-cap terminal or alternating spill, or genuinely rank-losing nonuniform borrows, seeking higher-stride reembedding with independent high-block stock and physical safety. Near-full alternating clear cannot yield direct literal +1 in either sign; aliases with actual overlap, delayed exits, and larger increments remain open. No all-time invariant or existence claim.


## Run 5 continuation (2027-01-01)

Read [run5.md](run5.md). Exact full-cap alternating-spill signed switch: m even, Q=10^m, u_i=a_i-D_(m-1-i), U=val(u), V=val(reverse u). Higher positive rank iff U+10V=10+j(10Q+1)/11, |j|<=12; bounded symmetric signed tape unique for each species. For m divisible4, j=0 admits 6^(m/4-1) independent actual payloads with u_even=-5 except u0=0, u1=-2,u_(m-1)=3, odd mirrored sums1; a digits alternating1,7, D physically alternating spill. Exact actual n=(Q-1)(aQ+D+1) -> z=(10Q+1)(Q-1)K, K=(Q+U)/10; old cap crosses Q and new positive quotient width2m. True next w=M*(Q-1)*(K+Q-rev(K-1))-99Q*C with C uniquely generated by actual adjacent digit ascents of K-1. Three safe rows. At m4 both factors retain; for all m>=8 in the constructed family both lost next clock. More broadly any j=0 realization with A=K-1 m digits, top1, units<=8 and next positive retention has m<=12 by paired physical borrow inequalities and total monotone digit drop. No all-time renewal.
- Derivation: c03735299d00573f2310402a1c36ff87a5434b8a.
- [run5_check.py](run5_check.py): 2791129e888b328ecae7e9de6983cb7b46623cb5, SHA256 71df12b8ec1f0607aebb39ddb48eeb5f591ada809e3f4d9fc98b878e1934f543. Six representative original-integer checks PASS at m=4,8,12,20,40,80, remote readback identical. No Lean executable or formal acceptance.
Next: analyze nonzero j symbolic species using unique symmetric tape and exact physical inequalities, or delayed return after both-factor loss. Seek same-next reembedding via actual reflected sums, not residue only. Do not repeat the zero-species construction or expand grids. P196 unresolved.


## Run 6 continuation (2027-01-01)

Read [run6.md](run6.md). New exact sharp positive-factor carry threshold: for R=10^r, r>=2, n=(R+1)H with digits(H)<=2r, R+1 divides T(n) iff normalization has NO carries or H=R^2-R+B (1<=B<R, units B nonzero), the unique full-spill regime. This follows from the two binary blocks of reversed physical carry E; alternating ±(R+1)/11 possibilities contradict pure-upper carries/true overflow. Explicit symmetric nonzero-j species from run5 are v endpoints j, odd 1-j, interior even j-10; -7<=j<=9 with center parity. All their new positive quotients have width <=2m at rank m+1, so none can retain rank through a nonzero carry correction in the next clock. First full spill yields H1=R^2+(10 rev_r(B)-2)R+B+1, width2r+1 or2r+2, but neither higher literal factor 10R±1 divides T(n). For B units1..8 and r>=3, second retention iff all cyclic pairs b_i+b_(r-i)<=9 (1<=i<r); exact nonuniform two-burst carry law then implies T((R+1)H1)=2(R+1)H1, so that row is already palindrome. Hence no safe second retention there.
- Paper derivation: c738c6a4c0317f697d51f909599e7b3c08eba762.
- [run6_check.py](run6_check.py): 697b33f29bcfed4d0891de4fca308af144cf7284, SHA256 6eaa44f84d8456b68547454b3141dfbb05f52f4642d64c60c8d9efeadff10aae. 100 selected exact original integer cases pass; remote blob matches executed local file. Initial width assertion was too narrow, corrected and rerun. Lean executable unavailable; no formal acceptance.
Next: units9 branch, with actual trailing zero and quotient width often 2r+2, exact 3-block carry congruence including possible third bit. Safe second retention exists in exploratory cases, but no inductive return; derive symbolic delayed exit or same-next repair, no new finite grid. P196 remains unresolved.


## Run 7 continuation (2027-01-01)

Read [run7.md](run7.md). Exact second-retention classification for all units9 B=10W+9, r>=4. W=0 yields palindrome. W>0: v=padded reverse_(r-1)(W), A=v-1, C=8R/10+W+1, J=R^2+AR+C; T(n)=10(R+1)J. With t=v10(v), second retention iff t=0 and C0+v0<=10, Ci+vi<=9 for i>=1, or t>0 and C0>0, Ci+vi<=9 for i>=t. Actual reversed carry E=(R+1)(R-10^(r-t))/9. Exact quotient H2=10R^2+[10(A+rev_r(C))+7]R+110W+11. Entire 2^(r-1) full-width {1,2} payload sector reduces to H2=11P for genuine palindrome P; top1 loses rank at third row (residue99), top2 has exact z=11(R+1)(2P-99R/10), then nonzero central-only physical carry forces fourth rank loss. Neither 10R+/-1 divides z (including gcd121); same-width carry-free plus stride+1 alias of y excluded by reflected-sum polynomial folding. No global return.
- Paper derivation: 5594f2f4f32d5690712e53325ed96a9ec7049b5c.
- [run7_check.py](run7_check.py): b6dbb22d5286596e420fefe5ab7393205911b591, SHA256 of executed local script 6b6ee8ae6adce7b7a23259bafbf5c1941c8ec5aa03f9275d38b928ed15abae10; 52 selected cases passed plus four B=9 boundary checks, no expanded grid. No Lean executable or formal acceptance.
Next: solve literal higher-rank congruence of general H2 subject to exact digit-pair inequalities, explore mixed high-central W and same-next aliases with genuinely nonzero physical carry/true width change. Do not repeat binary-positive branch or expand grids. P196 unresolved.


## Run 8 continuation (2027-01-01)

Read [run8.md](run8.md). Mixed high-central units9 W, r=2l+1, l even, odd digits1, nondecreasing even digits in1..6 with reflected shifted pair sum7. Exact run7 second retention produces y=11(R+1)P=(10R-1)H, H=(R+1)(11R/10+11rev(W)+8), so actual higher negative rank acquisition while retaining old positive factor. Actual y normalization carries interval r+1..2r+1, giving z=(10R-1)(2H-11X^2), X=10^l. Exact next folded carry counts are all1 except residue l; central carry repairs it iff even stock jumps1->6 at half. In unique full-jump branch f=T(z) still retains higher negative rank, with quotient cap a=(440X^2+101X-10)/90, remainder D=(881X^2+101X+35)/9. Physical D-a has no initial borrow but definite borrow at digit l+1 (9 versus0); run4 D>=a classification forces T(f) to lose higher negative rank. Five safe actual rows in this branch, no induction. Other monotone branches lose higher rank one clock earlier.
- Derivation: 9565e12be89cee29ba9fbdcf15ee4b60ce326505.
- [run8_check.py](run8_check.py): ed46861e93eab8d3a1fa1be5ba19932c61226ca8, SHA256 8423cc1ce5138bbc819ae8f58c36c088bd7d67ae8c06eac36ef6e174f4a24256. 18 executed representative checks PASS, no expanded grid. Lean executable absent, no formal acceptance.
Next: solve literal higher signed factor or physical same-next repair after exceptional f's forced borrow exit; alternatively drop monotonicity while preserving shifted alternating pair sum 7/2, allowing nonuniform central carry residue repair. Do not repeat monotone sector or increase finite grids. P196 unresolved.
